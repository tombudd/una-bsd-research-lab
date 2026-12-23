#!/usr/bin/env python3
"""Verification suite for Strong BSD Invariants, Canonical Heights & 2-Descent (V0.1).

Authorship Provenance: EXTERNALLY_ASSISTED_RESEARCH_PROTOTYPE_NOT_NATIVE_UNA
"""
from __future__ import annotations

import math
import unittest

import bsd_strong_invariants as sbsd


class TestStrongBsdInvariants(unittest.TestCase):
    def test_01_real_period_agm_matches_known_values(self) -> None:
        # y^2 = x^3 - x: Gamma(1/4)^2 / (2*sqrt(2*pi)) = 2.62205755429..., total = 5.2441151086...
        p0 = sbsd.compute_real_period_agm(-1, 0)
        self.assertEqual(p0["real_components"], 2)
        self.assertAlmostEqual(p0["omega_identity_component"], 2.6220575543, places=8)
        self.assertAlmostEqual(p0["omega_total_bsd"], 5.2441151086, places=8)

        # Conductor 5077a1: minimal Omega_plus = 2.07584399..., total = 4.15168798...
        p3 = sbsd.compute_real_period_agm(-112, 400, scale_u=2.0)
        self.assertEqual(p3["real_components"], 2)
        self.assertAlmostEqual(p3["omega_total_bsd"], 4.15168798, places=6)

        # Mordell y^2 = x^3 - 2 (Delta < 0, 1 real component)
        p1 = sbsd.compute_real_period_agm(0, -2)
        self.assertEqual(p1["real_components"], 1)
        self.assertGreater(p1["omega_total_bsd"], 2.0)

    def test_02_canonical_heights_and_regulators(self) -> None:
        # Rank 3 conductor 5077a1 known LMFDB regulator = 0.417143558758
        reg3 = sbsd.height_pairing_matrix([(0, 20), (4, 4), (-8, 28)], -112, doublings=5, scale_u=2)
        self.assertTrue(reg3["linearly_independent"])
        self.assertAlmostEqual(reg3["regulator"], 0.41714356, delta=0.01)

        # Rank 2 congruent-34: (-16, 120) and (-2, 48) linearly independent
        reg2 = sbsd.height_pairing_matrix([(-16, 120), (-2, 48)], -1156, doublings=5)
        self.assertTrue(reg2["linearly_independent"])
        self.assertGreater(reg2["regulator"], 1.0)

    def test_03_exact_two_descent_rank_lower_bounds(self) -> None:
        # Rank 0 curve y^2 = x^3 - x
        d0 = sbsd.verify_two_descent_rank_lower_bound(1, 0, -1, [])
        self.assertEqual(d0["proved_rank_lower_bound"], 0)

        # Rank 2 curve y^2 = x^3 - 1156x with (-16, 120), (-2, 48)
        d2 = sbsd.verify_two_descent_rank_lower_bound(34, 0, -34, [(-16, 120), (-2, 48)])
        self.assertEqual(d2["proved_rank_lower_bound"], 2)
        self.assertEqual(d2["subgroup_size"], 16)

    def test_04_full_strong_bsd_audit_5077a1(self) -> None:
        out = sbsd.run_strong_bsd_audit()
        self.assertEqual(out["status"], "PASS_STRONG_BSD_INVARIANTS_AND_2DESCENT_VERIFIED")
        self.assertTrue(out["verified"])
        ratio = out["rank3_conductor_5077"]["strong_bsd_ratio_predicted_over_lmfdb"]
        self.assertAlmostEqual(ratio, 1.0, delta=0.01)


if __name__ == "__main__":
    unittest.main(verbosity=2)
