#!/usr/bin/env python3
"""Tests for Self-Contained Analytic L^(r)(E, 1)/r! & Strong BSD Suite (V0.1).

Authorship Provenance: EXTERNALLY_ASSISTED_RESEARCH_PROTOTYPE_NOT_NATIVE_UNA
"""
from __future__ import annotations

import math
import unittest

import bsd_lfunction_evaluator as lf


class TestBsdLFunctionEvaluator(unittest.TestCase):
    def test_01_g_weight_continuity_at_boundary(self) -> None:
        # Check series (x=9.9999) vs integral (x=10.0001) continuity for r=1, 2, 3, 4
        for r in (1, 2, 3, 4):
            v_left = lf.g_weight(r, 9.9999)
            v_right = lf.g_weight(r, 10.0001)
            self.assertAlmostEqual(v_left, v_right, delta=1e-6)

    def test_02_self_contained_strong_bsd_ranks_0_to_3(self) -> None:
        out = lf.run_self_contained_strong_bsd_suite()
        self.assertEqual(out["status"], "PASS_SELF_CONTAINED_STRONG_BSD_RANKS_0_TO_3_VERIFIED")
        self.assertTrue(out["verified"])
        for c in out["curves"]:
            self.assertTrue(c["strong_bsd_consistent"], f"Failed on {c['label']}: {c}")
            self.assertAlmostEqual(c["implied_analytic_sha"], c["expected_sha"], delta=0.02)


if __name__ == "__main__":
    unittest.main(verbosity=2)
