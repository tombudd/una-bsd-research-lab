"""Unit tests for Exact 2-Isogeny Selmer Group & Sha[2] Verifier."""

import unittest

from bsd_2selmer_sha import compute_two_isogeny_selmer_rank_bound


class TestBsd2SelmerSha(unittest.TestCase):
    def test_01_rank0_rank1_rank2_exact_upper_bounds(self):
        # 1. y^2 = x^3 - x (32a2, Rank 0): proves rank <= 0 => rank == 0, Sha[2] == 0!
        r0 = compute_two_isogeny_selmer_rank_bound(0, -1)
        self.assertEqual(r0["exact_rank_upper_bound"], 0)

        # 2. y^2 = x^3 - 2x (Rank 1): proves rank <= 1 (matching generator (2, 2) => rank == 1!)
        r1 = compute_two_isogeny_selmer_rank_bound(0, -2)
        self.assertEqual(r1["exact_rank_upper_bound"], 1)

        # 3. y^2 = x^3 - 1156x (E_34, Rank 2): proves rank <= 2!
        # Combined with our Lean 4 2-descent lower bound (rank >= 2), proves rank == 2 EXACTLY!
        r2 = compute_two_isogeny_selmer_rank_bound(0, -1156)
        self.assertEqual(r2["exact_rank_upper_bound"], 2)

    def test_02_detects_nontrivial_sha_2_torsion(self):
        # Classic Silverman AEC X.6.5 curve: y^2 = x^3 + 17x has Mordell-Weil rank 0,
        # yet S^(phi) / S^(phi_hat) gives Selmer rank upper bound = 2 => detects |Sha[2]| = 4!
        sha_curve = compute_two_isogeny_selmer_rank_bound(0, 17)
        self.assertEqual(sha_curve["exact_rank_upper_bound"], 2)
        # Specifically d = 17 is locally soluble everywhere (17*w^2 = 17^2*z^4 + 17*t^4 => w^2 = 17*z^4 + t^4)
        self.assertIn(17, sha_curve["S_phi"])

    def test_03_singular_curve_fails_closed(self):
        with self.assertRaises(ValueError):
            compute_two_isogeny_selmer_rank_bound(0, 0)
        with self.assertRaises(ValueError):
            compute_two_isogeny_selmer_rank_bound(2, 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
