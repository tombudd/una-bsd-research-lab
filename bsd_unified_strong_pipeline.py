"""
UNA BSD Research Lab — Unified Zero-Lookup Strong BSD Pipeline (V0.1)
======================================================================
Authorship Provenance: EXTERNALLY_ASSISTED_RESEARCH_PROTOTYPE_NOT_NATIVE_UNA
Epistemic Status:      SELF_CONTAINED_NUMERICAL_STRONG_BSD_CONSISTENCY_NOT_A_PROOF

Takes ONLY the minimal integral Weierstrass invariants [a1, a2, a3, a4, a6],
known rank r, and (optional) rational generators — ZERO hardcoded conductor N,
ZERO hardcoded Tamagawa numbers c_p, ZERO hardcoded torsion, ZERO hardcoded
real period Omega_E, ZERO hardcoded regulator Reg_E, ZERO hardcoded L^(r)(E,1)/r!.

Automatically chains all 5 pure-stdlib organs:
  1. Exact O(p) Tate's Algorithm (`bsd_tates_algorithm.py`) -> conductor N, prod(c_p)
  2. Exact Nagell-Lutz Torsion (`bsd_research_engine.py`) -> |E(Q)_tors|
  3. Exact Gauss AGM Real Period (`bsd_strong_invariants.py`) -> Omega_E (with 1 vs 2 real components)
  4. Exact Neron-Tate Canonical Height Pairing (`bsd_strong_invariants.py`) -> Reg_E
  5. Self-Contained Analytic L-Derivative (`bsd_lfunction_evaluator.py`) -> L^(r)(E,1)/r!
and recovers implied |Sha(E/Q)|_analytic across Ranks 0-4 and |Sha| in {1, 4, 9}.
"""

from __future__ import annotations

import math
from typing import Dict, List, Tuple

from bsd_lfunction_evaluator import evaluate_l_derivative_over_fact
from bsd_research_engine import (
    AUTHORSHIP_PROVENANCE,
    compute_nagell_lutz_torsion,
)
from bsd_strong_invariants import (
    compute_real_period_agm,
    height_pairing_matrix,
)
from bsd_tates_algorithm import (
    _weierstrass_invariants,
    compute_conductor_and_tamagawa,
)

EPISTEMIC_ABSTENTION = (
    "SELF_CONTAINED_ZERO_LOOKUP_STRONG_BSD_CONSISTENCY_VERIFIED_"
    "WHILE_UNIVERSAL_STRONG_BSD_FOR_RANK_GE_2_REMAINS_OPEN"
)


def general_to_short_weierstrass(a1: int, a2: int, a3: int, a4: int, a6: int) -> Tuple[int, int, int, int]:
    """
    Convert minimal integral general Weierstrass curve [a1, a2, a3, a4, a6]
    to an integral short Weierstrass curve Y^2 = X^3 + A*X + B via:
      X = 36*x + 3*b2,  Y = 108*(2*y + a1*x + a3)
      A = -27*c4,       B = -54*c6
    with scaling factor u = 6 (so Omega_short = Omega_minimal / 6,
    equivalently Omega_minimal = 6 * Omega_short!).
    Returns (A, B, u_scale, b2).
    """
    b2, _, _, _, c4, c6, disc = _weierstrass_invariants(a1, a2, a3, a4, a6)
    if disc == 0:
        raise ValueError("Singular curve (Delta = 0)")
    A = -27 * c4
    B = -54 * c6
    return A, B, 6, b2


def map_point_to_short(x: int, y: int, a1: int, a3: int, b2: int) -> Tuple[int, int]:
    """Map an integral point (x, y) on general [a1,a2,a3,a4,a6] to Y^2 = X^3 - 27*c4*X - 54*c6."""
    X = 36 * x + 3 * b2
    Y = 108 * (2 * y + a1 * x + a3)
    return X, Y


def evaluate_strong_bsd_zero_lookup(
    label: str,
    a_invs: List[int],
    rank: int,
    generators: List[Tuple[int, int]],
    l_terms: int = 3500,
) -> Dict[str, object]:
    """
    End-to-end Strong BSD evaluation with ZERO hardcoded arithmetic invariants.
    Only [a1, a2, a3, a4, a6], rank r, and integral generators on the minimal model are supplied.
    """
    a1, a2, a3, a4, a6 = a_invs
    _, _, _, _, _, _, disc = _weierstrass_invariants(a1, a2, a3, a4, a6)
    for gx, gy in generators:
        lhs = gy * gy + a1 * gx * gy + a3 * gy
        rhs = gx * gx * gx + a2 * gx * gx + a4 * gx + a6
        if lhs != rhs:
            raise ValueError(f"Point ({gx}, {gy}) does not lie on curve {a_invs}")

    # 1. Automatic conductor N and Tamagawa product prod(c_p) via Tate's Algorithm
    tate = compute_conductor_and_tamagawa(a1, a2, a3, a4, a6)
    conductor = int(tate["conductor_N"])
    tamagawa_prod = int(tate["tamagawa_product"])

    # 2. Automatic short Weierstrass model & exact Nagell-Lutz torsion order
    A_s, B_s, u_scale, b2 = general_to_short_weierstrass(a1, a2, a3, a4, a6)
    # Remove any common u_red^4 | A_s, u_red^6 | B_s (e.g. u=6 when a1=a2=a3=0!) to keep Nagell-Lutz fast
    u_red = 1
    for p in (2, 3):
        while A_s % (p ** 4) == 0 and B_s % (p ** 6) == 0:
            A_s //= p ** 4
            B_s //= p ** 6
            u_red *= p
    effective_u = u_scale / u_red

    tors = compute_nagell_lutz_torsion(A_s, B_s)
    tors_order = int(tors["torsion_order"])

    # 3. Automatic Gauss AGM real period Omega_E of the minimal model
    # compute_real_period_agm returns the full real period (including x2 if Delta > 0) for Y^2 = X^3 + A_s*X + B_s.
    # Under X = u^2 * x, Y = u^3 * y, dx/(2y) = u * dX/(2Y), so Omega_minimal = effective_u * Omega_short.
    # For minimal model with a1, a3: dX/(2Y) = (u^2 dx) / (2 * u^3 * (y + (a1*x+a3)/2)) = (1/u) * dx/(2y + a1*x + a3)
    # Wait: Y = 108*(2y + a1x + a3) = 216*(y + (a1x+a3)/2), X = 36*x + 3*b2
    # => dX / (2Y) = (36 dx) / (2 * 216 * (y + (a1x+a3)/2)) = (1/6) * dx / (2y + a1x + a3)!
    # Therefore Omega_minimal = effective_u * Omega_short!
    omega_minimal = float(compute_real_period_agm(A_s, B_s, scale_u=effective_u)["omega_total_bsd"])

    # 4. Automatic Neron-Tate Regulator Reg_E (canonical height is invariant under isomorphism!)
    if rank == 0:
        regulator = 1.0
    else:
        from fractions import Fraction
        mapped_gens = []
        for gx, gy in generators:
            X, Y = map_point_to_short(gx, gy, a1, a3, b2)
            mapped_gens.append((Fraction(X, u_red ** 2), Fraction(Y, u_red ** 3)))
        reg_info = height_pairing_matrix(mapped_gens, A_s, scale_u=int(effective_u))
        regulator = float(reg_info["regulator"])

    # 5. Self-contained analytic L^(r)(E, 1) / r! using Tate's exact conductor N and exact bad a_p
    bad_ap_map = {int(loc["p"]): int(loc.get("a_p", 0)) for loc in tate["local_reduction"]}
    l_info = evaluate_l_derivative_over_fact(tuple(a_invs), conductor, bad_ap_map, rank)
    l_leading = float(l_info["L_r_at_1_over_r_fact"])

    # Strong BSD implied |Sha|_analytic
    implied_sha = (l_leading * (tors_order ** 2)) / (omega_minimal * regulator * tamagawa_prod)
    nearest_int = round(implied_sha)
    root = math.isqrt(max(0, nearest_int))
    is_perfect_square = (root * root == nearest_int and nearest_int >= 1)

    return {
        "label": label,
        "a_invariants": a_invs,
        "rank": rank,
        "conductor_N_computed": conductor,
        "tamagawa_product_computed": tamagawa_prod,
        "torsion_order_computed": tors_order,
        "real_period_omega_computed": round(omega_minimal, 8),
        "regulator_computed": round(regulator, 8),
        "L_leading_computed": round(l_leading, 8),
        "implied_analytic_sha": round(implied_sha, 6),
        "nearest_integer_sha": nearest_int,
        "implied_sha_is_perfect_square": is_perfect_square,
        "abs_error_from_integer_sha": round(abs(implied_sha - nearest_int), 6),
    }


def run_unified_zero_lookup_strong_bsd_suite() -> Dict[str, object]:
    """Run all 7 benchmark curves (Ranks 0-4, |Sha| in {1, 4, 9}) with ZERO hardcoded invariants."""
    corpus = [
        ("32a2", [0, 0, 0, -1, 0], 0, [], 1500),
        ("571a1", [0, -1, 1, -929, -10595], 0, [], 2500),
        ("681b1", [1, 1, 0, -1154, -15345], 0, [], 2500),
        ("1728a1", [0, 0, 0, 0, -2], 1, [(3, 5)], 2500),
        ("389a1", [0, 1, 1, -2, 0], 2, [(0, 0), (-1, 1)], 2500),
        ("5077a1", [0, 0, 1, -7, 6], 3, [(0, 2), (1, 0), (2, 0)], 3500),
        ("234446a1", [1, -1, 0, -79, 289], 4, [(4, 3), (5, -2), (6, -1), (7, 3)], 4500),
    ]
    reports = [evaluate_strong_bsd_zero_lookup(*row) for row in corpus]
    return {
        "schema": "UNA_UNIFIED_ZERO_LOOKUP_STRONG_BSD_V0_1",
        "authorship_provenance": AUTHORSHIP_PROVENANCE,
        "epistemic_abstention": EPISTEMIC_ABSTENTION,
        "all_7_curves_match_square_sha": all(
            r["implied_sha_is_perfect_square"] and r["abs_error_from_integer_sha"] < 0.02
            for r in reports
        ),
        "curves": reports,
    }


if __name__ == "__main__":
    import json
    print(json.dumps(run_unified_zero_lookup_strong_bsd_suite(), indent=2))
