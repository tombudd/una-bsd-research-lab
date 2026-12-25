#!/usr/bin/env python3
"""UNA BSD Research Lab Prototype — Pure Python Deterministic Engine (V0.2 Hardened).

Authorship Provenance:
  EXTERNALLY_ASSISTED_RESEARCH_PROTOTYPE_NOT_NATIVE_UNA
  Located outside the live UNA workspace for Founder-mediated review, testing,
  and optional native adoption/reimplementation by UNA/UltraCode (Task T-002).

Epistemic & Governance Invariants:
  - Pure Python stdlib only (math, fractions, hashlib, json) — zero LLM calls,
    zero network calls, zero writes to the live UNA workspace.
  - Preserves fail-closed epistemic abstention on rank >= 2 BSD.
  - Separates `computed_exact`, `empirical_heuristic`, and `literature_reference`
    claim tiers explicitly.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import math
from typing import Any

SCHEMA = "UNA_BSD_RESEARCH_LAB_ENGINE_V0_2"
AUTHORSHIP_PROVENANCE = "EXTERNALLY_ASSISTED_RESEARCH_PROTOTYPE_NOT_NATIVE_UNA"
MAX_SIEVE_LIMIT = 200_000
MAX_FP_PRIME = 100_000
MAX_FACTOR_TRIAL = 2_000_000

Point = tuple[Fraction, Fraction] | None  # None represents point at infinity O


def _canonical_sha256(payload: Any) -> str:
    raw = json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


# ============================================================================
# 1. DETERMINISTIC PRIMALITY, SIEVE & BOUNDED INTEGER FACTORIZATION
# ============================================================================

def is_prime(n: int) -> bool:
    """Exact deterministic primality test for small/medium integers."""
    if not isinstance(n, int) or isinstance(n, bool) or n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def sieve_primes(limit: int = 2000) -> list[int]:
    """Deterministic Sieve of Eratosthenes returning all primes <= limit."""
    if not isinstance(limit, int) or isinstance(limit, bool):
        raise ValueError("limit must be an integer")
    if limit > MAX_SIEVE_LIMIT:
        raise ValueError(f"limit {limit} exceeds safety bound {MAX_SIEVE_LIMIT}")
    if limit < 2:
        return []
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if is_p[p]:
            is_p[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
    return [i for i in range(2, limit + 1) if is_p[i]]


def prime_factors_with_multiplicity(n: int, *, max_trial: int = MAX_FACTOR_TRIAL) -> dict[int, int]:
    """Bounded trial-division factorization of |n| for n != 0.

    Raises ValueError if an unfactored cofactor exceeds max_trial^2 and is composite,
    preventing unbounded O(sqrt(|n|)) CPU hangs.
    """
    n = abs(int(n))
    if n <= 1:
        return {}
    factors: dict[int, int] = {}
    d = 2
    while d * d <= n and d <= max_trial:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        if d * d <= n:
            raise ValueError(f"Factorization safety bound exceeded (remaining cofactor {n})")
        factors[n] = factors.get(n, 0) + 1
    return factors


def _square_divisors(n: int) -> list[int]:
    """Return all positive integers y such that y^2 divides |n|."""
    factors = prime_factors_with_multiplicity(n)
    ys = [1]
    for p, exp in factors.items():
        max_k = exp // 2
        if max_k == 0:
            continue
        new_ys: list[int] = []
        p_pow = 1
        for _ in range(max_k + 1):
            for y in ys:
                new_ys.append(y * p_pow)
            p_pow *= p
        ys = new_ys
    return sorted(ys)


def _bisect_monotone_int_root(f, lo: int, hi: int) -> int | None:
    """Exact integer binary search for f(x) == 0 on a monotone interval [lo, hi]."""
    if lo > hi:
        return None
    flo = f(lo)
    if flo == 0:
        return lo
    fhi = f(hi)
    if fhi == 0:
        return hi
    if (flo > 0 and fhi > 0) or (flo < 0 and fhi < 0):
        return None
    increasing = flo < fhi
    while lo <= hi:
        mid = (lo + hi) // 2
        fm = f(mid)
        if fm == 0:
            return mid
        if (fm < 0) == increasing:
            lo = mid + 1
        else:
            hi = mid - 1
    return None


def _integer_roots_cubic(a_coeff: int, b_coeff: int, rhs: int) -> list[int]:
    """Find all integer roots of f(x) = x^3 + a_coeff * x + (b_coeff - rhs) = 0 in O(log |c|).

    Uses exact integer monotonic-interval bisection without factoring (b_coeff - rhs).
    """
    c = b_coeff - rhs
    f = lambda x: x * x * x + a_coeff * x + c
    # Cauchy bound for roots of monic x^3 + A*x + c = 0: |x| <= 1 + max(|A|, |c|)
    # Tighter safe bound: max(2, ceil(|c|^(1/3)) + 2, isqrt(|A|) + 2)
    bound = max(4, math.isqrt(abs(a_coeff)) + 3, int(round(abs(c) ** (1.0 / 3.0))) + 4)
    # Expand exponentially until f(-bound) < 0 < f(bound)
    while f(-bound) >= 0:
        bound *= 2
    while f(bound) <= 0:
        bound *= 2

    if a_coeff >= 0:
        # Strictly increasing on all of Z
        root = _bisect_monotone_int_root(f, -bound, bound)
        return [root] if root is not None else []

    # Local extrema at x = +- sqrt(-A / 3)
    crit = math.isqrt((-a_coeff) // 3)
    intervals = [
        (-bound, -crit - 1),
        (-crit, crit),
        (crit + 1, bound),
    ]
    roots: set[int] = set()
    for lo, hi in intervals:
        r = _bisect_monotone_int_root(f, lo, hi)
        if r is not None:
            roots.add(r)
    # Check boundary integers around critical points explicitly
    for x in (-crit - 1, -crit, -crit + 1, crit - 1, crit, crit + 1):
        if f(x) == 0:
            roots.add(x)
    return sorted(roots)


# ============================================================================
# 2. EXACT RATIONAL ELLIPTIC CURVE GROUP LAW & NAGELL-LUTZ TORSION
# ============================================================================

def _to_fraction_point(pt: Any) -> Point:
    if pt is None:
        return None
    x, y = pt
    return (Fraction(x), Fraction(y))


def ec_add(p1: Any, p2: Any, a_coeff: int) -> Point:
    """Exact group addition on y^2 = x^3 + A*x + B over Q."""
    q1 = _to_fraction_point(p1)
    q2 = _to_fraction_point(p2)
    if q1 is None:
        return q2
    if q2 is None:
        return q1
    x1, y1 = q1
    x2, y2 = q2
    if x1 == x2:
        if y1 + y2 == 0:
            return None
        lam = (3 * x1 * x1 + a_coeff) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    y3 = lam * (x1 - x3) - y1
    return (x3, y3)


def ec_point_order(pt: Any, a_coeff: int, max_order: int = 12) -> int | None:
    """Return exact torsion order <= max_order (Mazur bound = 12), or None if order > max_order."""
    q = _to_fraction_point(pt)
    if q is None:
        return 1
    if max_order < 2:
        return None
    cur: Point = q
    for k in range(1, max_order):
        if cur[0].denominator != 1 or cur[1].denominator != 1:
            return None
        cur = ec_add(cur, q, a_coeff)
        if cur is None:
            return k + 1
    return None


def compute_nagell_lutz_torsion(a_coeff: int, b_coeff: int) -> dict[str, Any]:
    """Compute exact rational torsion subgroup E(Q)_tors via Nagell-Lutz + Mazur's theorem."""
    a = int(a_coeff)
    b = int(b_coeff)
    d_nl = -4 * (a**3) - 27 * (b**2)
    disc = 16 * d_nl
    if disc == 0:
        return {
            "is_smooth": False,
            "discriminant": 0,
            "error": "SINGULAR_CURVE_DELTA_ZERO",
        }

    candidates: list[tuple[int, int]] = []
    for x in _integer_roots_cubic(a, b, 0):
        candidates.append((x, 0))
    for y in _square_divisors(d_nl):
        for x in _integer_roots_cubic(a, b, y * y):
            candidates.append((x, y))
            candidates.append((x, -y))

    torsion_points: list[dict[str, Any]] = []
    max_order_seen = 1
    for x, y in sorted(set(candidates)):
        order = ec_point_order((Fraction(x), Fraction(y)), a, max_order=12)
        if order is not None:
            torsion_points.append({"x": x, "y": y, "order": order})
            if order > max_order_seen:
                max_order_seen = order

    torsion_order = 1 + len(torsion_points)
    order_2_count = sum(1 for pt in torsion_points if pt["order"] == 2)
    if order_2_count == 3:
        mazur_structure = f"Z/2Z x Z/{torsion_order // 2}Z"
    else:
        mazur_structure = f"Z/{torsion_order}Z"

    return {
        "is_smooth": True,
        "equation": f"y^2 = x^3 + ({a})x + ({b})",
        "discriminant": disc,
        "torsion_order": torsion_order,
        "mazur_structure": mazur_structure,
        "max_element_order": max_order_seen,
        "finite_torsion_points": torsion_points,
    }


# ============================================================================
# 3. F_p POINT COUNTER, p-MINIMAL REDUCTION CLASSIFIER & GOLDFELD SCALING
# ============================================================================

def count_elliptic_curve_fp_points(a_coeff: int, b_coeff: int, p: int) -> dict[str, Any]:
    """Count projective F_p points #E(F_p) = 1 + #{(x,y) in F_p^2 : y^2 = x^3 + Ax + B mod p}."""
    if not is_prime(p):
        raise ValueError(f"p={p} must be a prime integer")
    if p > MAX_FP_PRIME:
        raise ValueError(f"p={p} exceeds safety bound {MAX_FP_PRIME}")

    qr_counts = [0] * p
    for y in range(p):
        qr_counts[(y * y) % p] += 1

    affine_pts = 0
    for x in range(p):
        rhs = (pow(x, 3, p) + a_coeff * x + b_coeff) % p
        affine_pts += qr_counts[rhs]

    total_pts = 1 + affine_pts
    a_p = p + 1 - total_pts
    hasse_bound = 2.0 * math.sqrt(p)
    # Exact integer Hasse inequality: |a_p| <= 2*sqrt(p)  <=>  a_p^2 <= 4*p
    hasse_ok = (a_p * a_p) <= (4 * p)
    return {
        "p": p,
        "fp_points": total_pts,
        "frobenius_trace_a_p": a_p,
        "hasse_bound_2sqrt_p": round(hasse_bound, 6),
        "hasse_bound_satisfied": hasse_ok,
    }


def classify_bad_reduction(a_coeff: int, b_coeff: int) -> list[dict[str, Any]]:
    """Classify primes dividing Delta = -16*(4A^3 + 27B^2), minimizing at each p >= 5 first."""
    a, b = int(a_coeff), int(b_coeff)
    disc = -16 * (4 * (a**3) + 27 * (b**2))
    if disc == 0:
        raise ValueError("SINGULAR_CURVE_DELTA_ZERO: cannot classify reduction on singular curve")

    bad_primes = prime_factors_with_multiplicity(disc)
    out: list[dict[str, Any]] = []
    for p, v_delta in sorted(bad_primes.items()):
        if p in (2, 3):
            red_type = "WILD_OR_SMALL_PRIME_REQUIRES_TATE_ALGORITHM"
            p_minimal = None
        else:
            # Strip p^4 | A and p^6 | B to obtain p-minimal short Weierstrass model
            am, bm = a, b
            p4, p6 = p**4, p**6
            while am % p4 == 0 and bm % p6 == 0:
                am //= p4
                bm //= p6
            p_minimal = (am == a and bm == b)
            disc_m = -16 * (4 * (am**3) + 27 * (bm**2))
            if disc_m % p != 0:
                red_type = "GOOD_REDUCTION_ON_MINIMAL_MODEL"
            else:
                c4_m = -48 * am
                c6_m = -864 * bm
                if c4_m % p == 0:
                    red_type = "ADDITIVE"
                else:
                    leg = pow((-c6_m * c4_m) % p, (p - 1) // 2, p)
                    red_type = "SPLIT_MULTIPLICATIVE" if leg == 1 else "NON_SPLIT_MULTIPLICATIVE"
        out.append({
            "p": p,
            "v_p_delta": v_delta,
            "p_minimal_input": p_minimal,
            "reduction_type": red_type,
        })
    return out


def analyze_curve(a_coeff: int, b_coeff: int, *, max_prime: int = 2000, skip_torsion: bool = False) -> dict[str, Any]:
    """Full deterministic BSD diagnostic on y^2 = x^3 + Ax + B."""
    if not isinstance(max_prime, int) or isinstance(max_prime, bool) or max_prime < 5:
        raise ValueError("max_prime must be an integer >= 5")

    a, b = int(a_coeff), int(b_coeff)
    disc = -16 * (4 * (a**3) + 27 * (b**2))
    if disc == 0:
        return {"is_smooth": False, "discriminant": 0, "error": "SINGULAR_CURVE_DELTA_ZERO"}

    j_invariant = Fraction(-1728 * ((4 * a) ** 3), disc)
    primes = [p for p in sieve_primes(max_prime) if p >= 5]
    good_primes = 0
    all_hasse_ok = True
    goldfeld_prod = 1.0
    sample_traces: list[dict[str, Any]] = []

    for p in primes:
        if disc % p == 0:
            continue
        good_primes += 1
        info = count_elliptic_curve_fp_points(a, b, p)
        if not info["hasse_bound_satisfied"]:
            all_hasse_ok = False
        goldfeld_prod *= info["fp_points"] / float(p)
        if len(sample_traces) < 5:
            sample_traces.append(info)

    if good_primes == 0:
        all_hasse_ok = False

    log_log_p = math.log(math.log(max_prime))
    bsd_log_ratio = math.log(goldfeld_prod) / log_log_p if (goldfeld_prod > 0 and log_log_p > 0) else 0.0
    torsion = (
        {"skipped": True, "reason": "SKIP_TORSION_REQUESTED"}
        if skip_torsion
        else compute_nagell_lutz_torsion(a, b)
    )

    return {
        "is_smooth": True,
        "equation": f"y^2 = x^3 + ({a})x + ({b})",
        "A": a,
        "B": b,
        "discriminant": disc,
        "j_invariant": f"{j_invariant.numerator}/{j_invariant.denominator}" if j_invariant.denominator != 1 else str(j_invariant.numerator),
        "max_prime": max_prime,
        "good_primes_evaluated": good_primes,
        "hasse_bound_all_good_primes": all_hasse_ok,
        "goldfeld_partial_product_N_p_over_p": round(goldfeld_prod, 6),
        "empirical_bsd_log_ratio": round(bsd_log_ratio, 4),
        "bad_reduction": classify_bad_reduction(a, b),
        "torsion": torsion,
        "sample_fp_traces": sample_traces,
    }


# ============================================================================
# 4. PATHOLOGICAL STRESS-TEST CORPUS, CEGIS GATE & T-002 COMPATIBLE ADAPTER
# ============================================================================

PATHOLOGICAL_CURVE_CORPUS = [
    {"id": "E_rank0_congruent_1", "A": -1, "B": 0, "known_rank": 0, "known_sha": 1, "expected_torsion": 4, "gzk_proved": True, "note": "CM j=1728, Z/2Z x Z/2Z"},
    {"id": "E_rank0_tors7_26b1", "A": -43, "B": 166, "known_rank": 0, "known_sha": 1, "expected_torsion": 7, "gzk_proved": True, "note": "Rank 0 with Z/7Z torsion (previously mislabeled Rank 3)"},
    {"id": "E_rank0_sha4_571a1", "A": -1204416, "B": -508759920, "known_rank": 0, "known_sha": 4, "expected_torsion": 1, "gzk_proved": True, "note": "Rank 0 with nontrivial Sha[2], |Sha|=4"},
    {"id": "E_rank1_congruent_2", "A": -2, "B": 0, "known_rank": 1, "known_sha": 1, "expected_torsion": 2, "gzk_proved": True, "note": "CM congruent-number rank 1"},
    {"id": "E_rank1_mordell", "A": 0, "B": -2, "known_rank": 1, "known_sha": 1, "expected_torsion": 1, "gzk_proved": True, "note": "Mordell rank 1, j=0, point (3,5)"},
    {"id": "E_rank2_congruent_34", "A": -1156, "B": 0, "known_rank": 2, "known_sha": 1, "expected_torsion": 4, "gzk_proved": False, "note": "Rank 2 open BSD regime"},
    {"id": "E_rank3_5077a1", "A": -112, "B": 400, "known_rank": 3, "known_sha": 1, "expected_torsion": 1, "gzk_proved": False, "note": "Minimal conductor-5077 Rank 3 curve"},
]


def run_bsd_research_lab(*, max_prime: int = 2000) -> dict[str, Any]:
    """Run full BSD stress-test suite and dynamically evaluated CEGIS falsification gate."""
    results: list[dict[str, Any]] = []
    all_hasse_ok = True
    torsion_checks_passed = True

    for spec in PATHOLOGICAL_CURVE_CORPUS:
        report = analyze_curve(spec["A"], spec["B"], max_prime=max_prime)
        if not report.get("is_smooth"):
            all_hasse_ok = False
            torsion_checks_passed = False
            results.append(report)
            continue
        report["curve_id"] = spec["id"]
        report["known_mordell_weil_rank"] = spec["known_rank"]
        report["gross_zagier_kolyvagin_theorem_applies"] = spec["gzk_proved"]
        report["literature_reference"] = {
            "claim_tier": "LITERATURE_REFERENCE_NOT_ENGINE_PROVED",
            "known_mordell_weil_rank": spec["known_rank"],
            "known_sha_order": spec["known_sha"],
        }
        report["note"] = spec["note"]
        if not report["hasse_bound_all_good_primes"]:
            all_hasse_ok = False
        if report["torsion"]["torsion_order"] != spec["expected_torsion"]:
            torsion_checks_passed = False
        results.append(report)

    by_id = {r["curve_id"]: r for r in results if "curve_id" in r}
    p0 = by_id["E_rank0_congruent_1"]["goldfeld_partial_product_N_p_over_p"]
    p1 = by_id["E_rank1_congruent_2"]["goldfeld_partial_product_N_p_over_p"]
    p2 = by_id["E_rank2_congruent_34"]["goldfeld_partial_product_N_p_over_p"]
    p3 = by_id["E_rank3_5077a1"]["goldfeld_partial_product_N_p_over_p"]
    monotonic_rank_scaling = (p0 < p1 < p2 < p3)

    # Dynamically evaluated CEGIS falsification checks
    cegis_1_falsified = (
        by_id["E_rank2_congruent_34"]["torsion"]["torsion_order"] > 1
        and by_id["E_rank2_congruent_34"]["known_mordell_weil_rank"] > 0
    )
    cegis_2_falsified = (
        by_id["E_rank0_tors7_26b1"]["torsion"]["torsion_order"] == 7
        and by_id["E_rank0_tors7_26b1"]["goldfeld_partial_product_N_p_over_p"] < p1
    )
    cegis_falsifications = [
        {
            "candidate_heuristic": "Nontrivial rational torsion (#E(Q)_tors > 1) implies Mordell-Weil rank == 0",
            "claim_tier": "COMPUTED_EXACT_TORSION_PLUS_LITERATURE_RANK",
            "status": "FALSIFIED_BY_COUNTEREXAMPLE" if cegis_1_falsified else "NOT_FALSIFIED",
            "counterexample_curve": "E_rank2_congruent_34",
            "evidence": {
                "torsion_order": by_id["E_rank2_congruent_34"]["torsion"]["torsion_order"],
                "known_mordell_weil_rank": by_id["E_rank2_congruent_34"]["known_mordell_weil_rank"],
            },
        },
        {
            "candidate_heuristic": "Curve y^2 = x^3 - 43x + 166 has trivial torsion and Rank-3 Goldfeld scaling",
            "claim_tier": "COMPUTED_EXACT_TORSION_PLUS_EMPIRICAL_HEURISTIC",
            "status": "FALSIFIED_BY_COUNTEREXAMPLE" if cegis_2_falsified else "NOT_FALSIFIED",
            "counterexample_curve": "E_rank0_tors7_26b1",
            "evidence": {
                "torsion_order": by_id["E_rank0_tors7_26b1"]["torsion"]["torsion_order"],
                "mazur_structure": by_id["E_rank0_tors7_26b1"]["torsion"]["mazur_structure"],
                "goldfeld_partial_product_N_p_over_p": by_id["E_rank0_tors7_26b1"]["goldfeld_partial_product_N_p_over_p"],
            },
        },
    ]

    verified = all_hasse_ok and torsion_checks_passed and monotonic_rank_scaling and cegis_1_falsified and cegis_2_falsified
    payload = {
        "schema": SCHEMA,
        "domain": "BIRCH_SWINNERTON_DYER_ELLIPTIC_CURVE_FP_EXPLORER",
        "authorship_status": AUTHORSHIP_PROVENANCE,
        "status": "PASS_HASSE_WEIL_TRACES_AND_BSD_GOLDFELD_SCALING_VERIFIED" if verified else "HOLD_BSD_TRACE_DRIFT",
        "verified": verified,
        "max_prime": max_prime,
        "all_hasse_bounds_verified": all_hasse_ok,
        "all_torsion_checks_passed": torsion_checks_passed,
        "monotonic_rank_0_to_3_scaling": monotonic_rank_scaling,
        "rank_ladder_goldfeld_products": {
            "rank_0": p0,
            "rank_1": p1,
            "rank_2": p2,
            "rank_3": p3,
        },
        "cegis_falsifications": cegis_falsifications,
        "epistemic_abstention": "RANK_LE_1_PROVED_BY_GROSS_ZAGIER_KOLYVAGIN_WHILE_GENERAL_RANK_GE_2_BSD_REMAINS_OPEN",
        "curves_evaluated": results,
    }
    payload["receipt_sha256"] = _canonical_sha256(payload)
    return payload


def explore_bsd_elliptic_curve_l_factors(*, max_prime: int = 2000) -> dict[str, Any]:
    """Drop-in T-002 compatible entrypoint matching millennium_sublemma_explorer_v0_1.py."""
    return run_bsd_research_lab(max_prime=max_prime)


if __name__ == "__main__":
    print(json.dumps(explore_bsd_elliptic_curve_l_factors(), indent=2))
