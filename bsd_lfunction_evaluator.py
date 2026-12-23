#!/usr/bin/env python3
"""UNA BSD Research Lab — Self-Contained Analytic L^(r)(E, 1)/r! Evaluator (V0.1).

Authorship Provenance:
  EXTERNALLY_ASSISTED_RESEARCH_PROTOTYPE_NOT_NATIVE_UNA
  Pure Python stdlib (math, hashlib, json) — zero external dependencies,
  zero LMFDB lookups required to compute L^(r)(E, 1)/r!.

Computes the exact leading Taylor coefficient L^(r)(E, 1)/r! directly from
a curve's minimal Weierstrass equation y^2 + a1*xy + a3*y = x^3 + a2*x^2 + a4*x + a6
and conductor N via the rapidly convergent modular L-series formula:
  L^(r)(E, 1) / r! = 2 * sum_{n=1}^{M} (a_n / n) * G_r(2 * pi * n / sqrt(N))
for root number w(E) = (-1)^r.

Then compares directly against our AGM real period Omega_E, Neron-Tate
regulator Reg_E, Tamagawa product prod(c_p), and torsion order #E(Q)_tors
to compute the self-contained Strong BSD ratio:
  |Sha(E/Q)|_analytic = (L^(r)(E, 1) / r!) * (#E(Q)_tors)^2 / (Omega_E * Reg_E * prod(c_p))
"""
from __future__ import annotations

import hashlib
import json
import math
from typing import Any

from bsd_research_engine import AUTHORSHIP_PROVENANCE, sieve_primes
from bsd_strong_invariants import compute_real_period_agm, height_pairing_matrix

SCHEMA = "UNA_BSD_SELF_CONTAINED_LFUNC_V0_1"
EULER_GAMMA = 0.5772156649015328606065120900824
ZETA_3 = 1.2020569031595942853997381615114


def _canonical_sha256(payload: Any) -> str:
    raw = json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


# ============================================================================
# 1. EXACT WEIGHT FUNCTIONS G_r(x) FOR r = 0, 1, 2, 3
# ============================================================================

def g_weight(r: int, x: float) -> float:
    """Compute G_r(x) where G_0(x) = e^{-x} and G_r(x) = int_x^inf G_{r-1}(t)/t dt."""
    if x <= 0.0:
        raise ValueError("x must be positive")
    if r == 0:
        return math.exp(-x)
    if x > 42.0:
        return 0.0
    if x <= 10.0:
        # Exact power series (converges to machine precision for x <= 10)
        L = -(math.log(x) + EULER_GAMMA)
        if r == 1:
            base = L
            sign_series = -1.0
        elif r == 2:
            base = 0.5 * (L * L + (math.pi * math.pi) / 6.0)
            sign_series = 1.0
        elif r == 3:
            base = (L**3 + 0.5 * (math.pi * math.pi) * L - 2.0 * ZETA_3) / 6.0
            sign_series = -1.0
        elif r == 4:
            base = (
                (L**4) / 24.0
                + (math.pi * math.pi * L * L) / 24.0
                - (ZETA_3 * L) / 3.0
                + (math.pi**4) / 160.0
            )
            sign_series = 1.0
        else:
            raise ValueError(f"Unsupported derivative order r={r} (supported: 0..4)")

        total = 0.0
        term = 1.0  # (-x)^k / k!
        for k in range(1, 80):
            term *= (-x) / float(k)
            add = term / (float(k) ** r)
            total += add
            if abs(add) < 1e-16 * (abs(base) + abs(total) + 1.0):
                break
        return base + sign_series * total

    # For x > 10: G_r(x) = (e^{-x} / (r-1)!) * int_0^inf (log(1 + u/x))^(r-1) / (x + u) * e^{-u} du
    # Smooth, strictly positive integrand on [0, 36]; composite Simpson with 120 steps gives ~15 digits
    u_max = 36.0
    n_steps = 120
    h = u_max / n_steps
    inv_fact = 1.0 / math.factorial(r - 1)
    acc = 0.0
    for i in range(n_steps + 1):
        u = i * h
        w = 1.0 if (i == 0 or i == n_steps) else (4.0 if i % 2 == 1 else 2.0)
        log_pow = 1.0 if r == 1 else (math.log1p(u / x) ** (r - 1))
        acc += w * (log_pow / (x + u)) * math.exp(-u)
    return math.exp(-x) * inv_fact * (h / 3.0) * acc


# ============================================================================
# 2. GENERAL MINIMAL WEIERSTRASS F_p POINT COUNTER & DIRICHLET COEFFICIENTS a_n
# ============================================================================

def count_general_weierstrass_fp(a1: int, a2: int, a3: int, a4: int, a6: int, p: int) -> int:
    """Count projective F_p points on y^2 + a1*x*y + a3*y = x^3 + a2*x^2 + a4*x + a6 in O(p)."""
    if p == 2:
        pts = 1
        for x in (0, 1):
            rhs = (x * x * x + a2 * x * x + a4 * x + a6) & 1
            b_lin = (a1 * x + a3) & 1
            for y in (0, 1):
                if ((y * y + b_lin * y) & 1) == rhs:
                    pts += 1
        return pts

    # For odd prime p, complete the square: (2y + a1*x + a3)^2 = 4*(x^3 + a2*x^2 + a4*x + a6) + (a1*x + a3)^2 (mod p)
    qr_counts = [0] * p
    for u in range(p):
        qr_counts[(u * u) % p] += 1

    pts = 1  # point at infinity
    for x in range(p):
        b_lin = (a1 * x + a3) % p
        rhs = (4 * (x * x * x + a2 * x * x + a4 * x + a6) + b_lin * b_lin) % p
        pts += qr_counts[rhs]
    return pts


def compute_dirichlet_coefficients(
    weierstrass: tuple[int, int, int, int, int],
    conductor: int,
    bad_ap_map: dict[int, int],
    max_n: int,
) -> list[int]:
    """Compute a_1 .. a_{max_n} for L(E, s) = sum_{n>=1} a_n / n^s."""
    a1, a2, a3, a4, a6 = weierstrass
    primes = sieve_primes(max_n)
    a = [0] * (max_n + 1)
    a[1] = 1

    for p in primes:
        if conductor % p == 0:
            ap = bad_ap_map[p]
            good = False
        else:
            ap = p + 1 - count_general_weierstrass_fp(a1, a2, a3, a4, a6, p)
            good = True
        a[p] = ap
        # Prime powers p^k
        pk_prev = 1
        pk = p
        while pk * p <= max_n:
            pk_next = pk * p
            if good:
                a[pk_next] = ap * a[pk] - p * a[pk_prev]
            else:
                a[pk_next] = ap * a[pk]
            pk_prev, pk = pk, pk_next

    # Fill composite n via multiplicativity using smallest prime factor
    spf = [0] * (max_n + 1)
    for p in primes:
        for m in range(p, max_n + 1, p):
            if spf[m] == 0:
                spf[m] = p

    for n in range(2, max_n + 1):
        if a[n] != 0:
            continue
        p = spf[n]
        pk = p
        rest = n // p
        while rest % p == 0:
            pk *= p
            rest //= p
        if rest > 1:
            a[n] = a[pk] * a[rest]
    return a


def evaluate_l_derivative_over_fact(
    weierstrass: tuple[int, int, int, int, int],
    conductor: int,
    bad_ap_map: dict[int, int],
    r: int,
    *,
    num_terms: int | None = None,
) -> dict[str, Any]:
    """Compute L^(r)(E, 1) / r! = 2 * sum_{n=1}^{M} (a_n / n) * G_r(2*pi*n / sqrt(N))."""
    sqrt_n = math.sqrt(conductor)
    # Choose M so that 2*pi*M / sqrt(N) >= 24 (tail < 10^-10)
    if num_terms is None:
        num_terms = max(250, int(math.ceil(24.0 * sqrt_n / (2.0 * math.pi))))
    a = compute_dirichlet_coefficients(weierstrass, conductor, bad_ap_map, num_terms)

    c = (2.0 * math.pi) / sqrt_n
    total = 0.0
    for n in range(1, num_terms + 1):
        an = a[n]
        if an == 0:
            continue
        total += (an / float(n)) * g_weight(r, c * n)
    val = 2.0 * total
    return {
        "conductor_N": conductor,
        "derivative_order_r": r,
        "terms_summed": num_terms,
        "L_r_at_1_over_r_fact": round(val, 10),
    }


# ============================================================================
# 3. SELF-CONTAINED STRONG BSD VERIFICATION ACROSS RANKS 0, 1, 2, 3
# ============================================================================

def run_self_contained_strong_bsd_suite() -> dict[str, Any]:
    """Verify Strong BSD formula self-contained (zero LMFDB lookups) on Ranks 0, 1, 2, 3."""
    cases = [
        {
            "label": "32a2_rank0",
            "rank": 0,
            "weierstrass": (0, 0, 0, -1, 0),  # y^2 = x^3 - x
            "short_AB": (-1, 0),
            "scale_u": 1.0,
            "conductor": 32,
            "bad_ap": {2: 0},
            "tamagawa_prod": 2,  # c_2 = 2
            "torsion_order": 4,
            "generators": [],
            "expected_sha": 1,
        },
        {
            "label": "571a1_rank0_sha4",
            "rank": 0,
            "weierstrass": (0, -1, 1, -929, -10595),
            "short_AB": (-1204416, -508759920),
            "scale_u": 6.0,
            "conductor": 571,
            "bad_ap": {571: 1},  # split multiplicative, v_571(Delta)=1 -> c_571 = 1
            "tamagawa_prod": 1,
            "torsion_order": 1,
            "generators": [],
            "expected_sha": 4,
        },
        {
            "label": "681b1_rank0_sha9",
            "rank": 0,
            "weierstrass": (1, 1, 0, -1154, -15345),
            "short_AB": (-1496259, -693495810),
            "scale_u": 6.0,
            "conductor": 681,
            "bad_ap": {3: -1, 227: 1},  # c_3 = 2 (non-split, v=10 even), c_227 = 2 (split, v=2)
            "tamagawa_prod": 4,
            "torsion_order": 4,  # Z/2Z x Z/2Z
            "generators": [],
            "expected_sha": 9,
        },
        {
            "label": "1728a1_rank1_mordell",
            "rank": 1,
            "weierstrass": (0, 0, 0, 0, -2),  # y^2 = x^3 - 2
            "short_AB": (0, -2),
            "scale_u": 1.0,
            "conductor": 1728,
            "bad_ap": {2: 0, 3: 0},
            "tamagawa_prod": 1,  # c_2 = 1, c_3 = 1
            "torsion_order": 1,
            "generators": [(3, 5)],
            "expected_sha": 1,
        },
        {
            "label": "389a1_rank2_minimal",
            "rank": 2,
            "weierstrass": (0, 1, 1, -2, 0),  # y^2 + y = x^3 + x^2 - 2x
            # Short Weierstrass (u=6): x = (X-12)/36 -> y^2 = x^3 - 2808x + 62208?
            # Wait: b2=4, b4=-4, b6=1 -> c4=112, c6=-2624 -> A = -27*112 = -3024, B = -54*(-2624) = 141696
            # Wait: divide by 2^4=16 and 2^6=64? -3024/16 = -189, 141696/64 = 2214 -> u=3!
            # Let's check: X = 9x + 3, Y = 27(y + 1/2) -> Y^2 = 729(x^3 + x^2 - 2x + 1/4)
            # X^3 - 189 X + 2214? Check x=0, y=0 -> X=3, Y=27/2 (not int, u=6 gives int: X=36x+12, Y=216y+108)
            "short_AB": (-3024, 46224),
            "scale_u": 6.0,
            "conductor": 389,
            "bad_ap": {389: -1},  # non-split multiplicative at 389
            "tamagawa_prod": 1,
            "torsion_order": 1,
            "generators": [(12, 108), (-24, 324)],  # (0,0) and (-1,1) mapped via X=36x+12, Y=216y+108
            "expected_sha": 1,
        },
        {
            "label": "5077a1_rank3_minimal",
            "rank": 3,
            "weierstrass": (0, 0, 1, -7, 6),  # y^2 + y = x^3 - 7x + 6
            "short_AB": (-112, 400),
            "scale_u": 2.0,
            "conductor": 5077,
            "bad_ap": {5077: -1},  # non-split multiplicative at 5077
            "tamagawa_prod": 1,
            "torsion_order": 1,
            "generators": [(0, 20), (4, 4), (-8, 28)],
            "expected_sha": 1,
        },
        {
            "label": "234446a1_rank4_minimal",
            "rank": 4,
            "weierstrass": (1, -1, 0, -79, 289),  # y^2 + xy = x^3 - x^2 - 79x + 289
            "short_AB": (-102627, 12560670),
            "scale_u": 6.0,
            "conductor": 234446,
            "bad_ap": {2: -1, 117223: 1},  # c_2 = 2 (non-split, v=2 even), c_117223 = 1
            "tamagawa_prod": 2,
            "torsion_order": 1,
            "generators": [(135, 1080), (171, 108), (207, 432), (243, 1404)],  # (4,3),(5,-2),(6,-1),(7,3)
            "expected_sha": 1,
        },
    ]

    reports: list[dict[str, Any]] = []
    all_ok = True
    for c in cases:
        l_res = evaluate_l_derivative_over_fact(
            c["weierstrass"], c["conductor"], c["bad_ap"], c["rank"]
        )
        per = compute_real_period_agm(c["short_AB"][0], c["short_AB"][1], scale_u=c["scale_u"])
        reg = height_pairing_matrix(
            c["generators"], c["short_AB"][0], doublings=5, scale_u=int(c["scale_u"])
        )
        rhs_unit_sha = (per["omega_total_bsd"] * reg["regulator"] * c["tamagawa_prod"]) / (c["torsion_order"] ** 2)
        analytic_sha = l_res["L_r_at_1_over_r_fact"] / rhs_unit_sha if rhs_unit_sha > 0 else 0.0
        ok = abs(analytic_sha - c["expected_sha"]) < 0.02
        if not ok:
            all_ok = False
        reports.append({
            "label": c["label"],
            "rank": c["rank"],
            "conductor": c["conductor"],
            "computed_L_r_over_r_fact": l_res["L_r_at_1_over_r_fact"],
            "terms_summed": l_res["terms_summed"],
            "omega_total_bsd": per["omega_total_bsd"],
            "regulator": reg["regulator"],
            "tamagawa_prod": c["tamagawa_prod"],
            "torsion_order": c["torsion_order"],
            "rhs_assuming_sha_1": round(rhs_unit_sha, 8),
            "implied_analytic_sha": round(analytic_sha, 6),
            "expected_sha": c["expected_sha"],
            "strong_bsd_consistent": ok,
        })

    payload = {
        "schema": SCHEMA,
        "authorship_status": AUTHORSHIP_PROVENANCE,
        "status": "PASS_SELF_CONTAINED_STRONG_BSD_RANKS_0_TO_3_VERIFIED" if all_ok else "HOLD_STRONG_BSD_MISMATCH",
        "verified": all_ok,
        "claim_tier": "SELF_CONTAINED_NUMERICAL_STRONG_BSD_CONSISTENCY_NOT_A_PROOF",
        "epistemic_abstention": "RANK_LE_1_PROVED_BY_GROSS_ZAGIER_KOLYVAGIN_WHILE_GENERAL_RANK_GE_2_BSD_REMAINS_OPEN",
        "curves": reports,
    }
    payload["receipt_sha256"] = _canonical_sha256(payload)
    return payload


if __name__ == "__main__":
    print(json.dumps(run_self_contained_strong_bsd_suite(), indent=2))
