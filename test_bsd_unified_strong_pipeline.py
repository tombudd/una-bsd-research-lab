"""Unit tests for the Unified Zero-Lookup Strong BSD Pipeline (Ranks 0-4, |Sha| in {1, 4, 9})."""

import unittest

from bsd_unified_strong_pipeline import run_unified_zero_lookup_strong_bsd_suite


class TestUnifiedZeroLookupStrongBsd(unittest.TestCase):
    def test_01_all_7_curves_zero_lookup_strong_bsd(self):
        report = run_unified_zero_lookup_strong_bsd_suite()
        self.assertTrue(report["all_7_curves_match_square_sha"], f"Failed: {report}")
        expected_sha = {
            "32a2": 1,
            "571a1": 4,
            "681b1": 9,
            "1728a1": 1,
            "389a1": 1,
            "5077a1": 1,
            "234446a1": 1,
        }
        for c in report["curves"]:
            self.assertEqual(c["nearest_integer_sha"], expected_sha[c["label"]], f"Sha mismatch on {c['label']}: {c}")
            self.assertLess(c["abs_error_from_integer_sha"], 0.015, f"High error on {c['label']}: {c}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
