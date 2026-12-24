"""Unit tests for Exact Tate's Algorithm across all 7 Strong BSD benchmark curves."""

import unittest

from bsd_tates_algorithm import compute_conductor_and_tamagawa


class TestBsdTatesAlgorithm(unittest.TestCase):
    def test_01_all_7_strong_bsd_benchmark_curves_automatic(self):
        # (LMFDB label, [a1,a2,a3,a4,a6], expected_conductor_N, expected_tamagawa_product)
        curves = [
            ("32a2", [0, 0, 0, -1, 0], 32, 2),
            ("571a1", [0, -1, 1, -929, -10595], 571, 1),
            ("681b1", [1, 1, 0, -1154, -15345], 681, 4),
            ("1728a1", [0, 0, 0, 0, -2], 1728, 1),
            ("389a1", [0, 1, 1, -2, 0], 389, 1),
            ("5077a1", [0, 0, 1, -7, 6], 5077, 1),
            ("234446a1", [1, -1, 0, -79, 289], 234446, 2),
        ]
        for label, invs, exp_N, exp_cp in curves:
            res = compute_conductor_and_tamagawa(*invs)
            self.assertEqual(res["conductor_N"], exp_N, f"Conductor mismatch on {label}: {res}")
            self.assertEqual(res["tamagawa_product"], exp_cp, f"Tamagawa mismatch on {label}: {res}")

    def test_02_non_minimal_scaling_auto_minimized(self):
        # 5077a1 scaled by u = 2: a_i -> 2^i * a_i still gives exact conductor 5077, c_p = 1!
        res = compute_conductor_and_tamagawa(0, 0, 8, -112, 384)
        self.assertEqual(res["conductor_N"], 5077)
        self.assertEqual(res["tamagawa_product"], 1)

    def test_03_singular_curve_fails_closed(self):
        with self.assertRaises(ValueError):
            compute_conductor_and_tamagawa(0, 0, 0, 0, 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
