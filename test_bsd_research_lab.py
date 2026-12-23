#!/usr/bin/env python3
"""Hardened Full-Spectrum Verification Suite for UNA BSD Research Lab (V0.2).

Authorship Provenance: EXTERNALLY_ASSISTED_RESEARCH_PROTOTYPE_NOT_NATIVE_UNA
Covers Red, Blue, White, and Green Team regression findings.
"""
from __future__ import annotations

from fractions import Fraction
import time
import unittest

import bsd_research_engine as eng


class TestUnaBsdResearchLabHardened(unittest.TestCase):
    def test_01_nagell_lutz_torsion_z7z_and_mazur_edge_cases(self) -> None:
        res = eng.compute_nagell_lutz_torsion(-43, 166)
        self.assertTrue(res["is_smooth"])
        self.assertEqual(res["torsion_order"], 7)
        self.assertEqual(res["mazur_structure"], "Z/7Z")
        pts = {(p["x"], p["y"]): p["order"] for p in res["finite_torsion_points"]}
        self.assertEqual(pts[(3, 8)], 7)

        # Red Team benchmark: Z/2Z x Z/8Z curve (19-digit discriminant) must be fast (< 1.0s)
        t0 = time.perf_counter()
        z2xz8 = eng.compute_nagell_lutz_torsion(-1386747, 368636886)
        dt = time.perf_counter() - t0
        self.assertEqual(z2xz8["torsion_order"], 16)
        self.assertEqual(z2xz8["mazur_structure"], "Z/2Z x Z/8Z")
        self.assertLess(dt, 1.0, f"Nagell-Lutz took {dt:.2f}s (expected < 1.0s)")

        # 571a1 (|Sha|=4) torsion is Z/1Z
        sha4 = eng.compute_nagell_lutz_torsion(-1204416, -508759920)
        self.assertEqual(sha4["torsion_order"], 1)
        self.assertEqual(sha4["mazur_structure"], "Z/1Z")

    def test_02_nagell_lutz_klein4_trivial_and_singular_fail_closed(self) -> None:
        r0 = eng.compute_nagell_lutz_torsion(-1, 0)
        self.assertEqual(r0["torsion_order"], 4)
        self.assertEqual(r0["mazur_structure"], "Z/2Z x Z/2Z")

        r3 = eng.compute_nagell_lutz_torsion(-112, 400)
        self.assertEqual(r3["torsion_order"], 1)
        self.assertEqual(r3["mazur_structure"], "Z/1Z")

        # Singular curve Delta == 0 fails closed with unified error code
        for fn in (eng.compute_nagell_lutz_torsion, eng.analyze_curve):
            sing = fn(0, 0)
            self.assertFalse(sing["is_smooth"])
            self.assertEqual(sing["error"], "SINGULAR_CURVE_DELTA_ZERO")

    def test_03_ec_group_law_identity_inverse_and_order_bound(self) -> None:
        p = (3, 8)  # int tuple coercion test
        self.assertEqual(eng.ec_add(None, p, -43), (Fraction(3), Fraction(8)))
        self.assertEqual(eng.ec_add(p, None, -43), (Fraction(3), Fraction(8)))
        self.assertIsNone(eng.ec_add(p, (3, -8), -43))
        self.assertEqual(eng.ec_point_order(None, -43), 1)
        # Off-by-one regression: max_order=6 must return None for an order-7 point
        self.assertIsNone(eng.ec_point_order(p, -43, max_order=6))
        self.assertEqual(eng.ec_point_order(p, -43, max_order=7), 7)

    def test_04_prime_sieve_fp_validation_and_exact_traces(self) -> None:
        self.assertEqual(eng.sieve_primes(0), [])
        self.assertEqual(eng.sieve_primes(1), [])
        primes = eng.sieve_primes(2000)
        self.assertEqual(len(primes), 303)
        self.assertEqual((primes[0], primes[-1]), (2, 1999))

        for bad_p in (-3, 0, 1, 4, 9, 15):
            with self.assertRaises(ValueError):
                eng.count_elliptic_curve_fp_points(-1, 0, bad_p)

        # Cross-check exact F_p traces matching Lean 4 bsd_sublemmas.lean
        t7 = eng.count_elliptic_curve_fp_points(-112, 400, 7)
        t11 = eng.count_elliptic_curve_fp_points(-112, 400, 11)
        t13 = eng.count_elliptic_curve_fp_points(-112, 400, 13)
        self.assertEqual(t7["frobenius_trace_a_p"], -4)
        self.assertEqual(t11["frobenius_trace_a_p"], -6)
        self.assertEqual(t13["frobenius_trace_a_p"], -4)
        self.assertIn("hasse_bound_2sqrt_p", t7)

    def test_05_bad_reduction_all_types_and_nonminimal_model(self) -> None:
        # Non-split multiplicative at 5077
        bad_5077 = {e["p"]: e["reduction_type"] for e in eng.classify_bad_reduction(-112, 400)}
        self.assertEqual(bad_5077[5077], "NON_SPLIT_MULTIPLICATIVE")
        self.assertEqual(bad_5077[2], "WILD_OR_SMALL_PRIME_REQUIRES_TATE_ALGORITHM")

        # Split multiplicative at 571 on 571a1
        bad_571 = {e["p"]: e["reduction_type"] for e in eng.classify_bad_reduction(-1204416, -508759920)}
        self.assertEqual(bad_571[571], "SPLIT_MULTIPLICATIVE")

        # Additive at 17 on y^2 = x^3 - 1156x
        bad_34 = {e["p"]: e["reduction_type"] for e in eng.classify_bad_reduction(-1156, 0)}
        self.assertEqual(bad_34[17], "ADDITIVE")

        # Non-minimal model y^2 = x^3 - 5^4 x has GOOD reduction at p=5 on minimal model
        bad_nonmin = {e["p"]: e["reduction_type"] for e in eng.classify_bad_reduction(-625, 0)}
        self.assertEqual(bad_nonmin[5], "GOOD_REDUCTION_ON_MINIMAL_MODEL")

        # Singular curve raises ValueError
        with self.assertRaises(ValueError):
            eng.classify_bad_reduction(0, 0)

    def test_06_analyze_curve_guards_and_full_t002_contract(self) -> None:
        for bad_max in (-5, 0, 1, 2, 4):
            with self.assertRaises(ValueError):
                eng.analyze_curve(-1, 0, max_prime=bad_max)

        out1 = eng.explore_bsd_elliptic_curve_l_factors(max_prime=2000)
        out2 = eng.explore_bsd_elliptic_curve_l_factors(max_prime=2000)
        self.assertEqual(out1["receipt_sha256"], out2["receipt_sha256"])
        self.assertEqual(len(out1["receipt_sha256"]), 64)
        self.assertEqual(out1["domain"], "BIRCH_SWINNERTON_DYER_ELLIPTIC_CURVE_FP_EXPLORER")
        self.assertEqual(out1["status"], "PASS_HASSE_WEIL_TRACES_AND_BSD_GOLDFELD_SCALING_VERIFIED")
        self.assertEqual(out1["authorship_status"], "EXTERNALLY_ASSISTED_RESEARCH_PROTOTYPE_NOT_NATIVE_UNA")
        self.assertTrue(out1["verified"])
        self.assertTrue(out1["all_hasse_bounds_verified"])
        self.assertTrue(out1["all_torsion_checks_passed"])
        self.assertTrue(out1["monotonic_rank_0_to_3_scaling"])
        self.assertEqual(
            out1["epistemic_abstention"],
            "RANK_LE_1_PROVED_BY_GROSS_ZAGIER_KOLYVAGIN_WHILE_GENERAL_RANK_GE_2_BSD_REMAINS_OPEN",
        )
        self.assertEqual(len(out1["cegis_falsifications"]), 2)
        for f in out1["cegis_falsifications"]:
            self.assertEqual(f["status"], "FALSIFIED_BY_COUNTEREXAMPLE")


if __name__ == "__main__":
    unittest.main(verbosity=2)
