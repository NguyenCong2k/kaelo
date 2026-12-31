"""Hardening regressions for the exact Farkas certificate verifier (STAGE 1)."""
import unittest

from tools.linear import _certify_farkas_int


class FarkasCertificate(unittest.TestCase):
    def test_valid_certificate(self):
        rows = [(((0, 1),), 0)]  # x <= 0
        self.assertTrue(_certify_farkas_int(rows, {0: 1}, {0: 0}, [1]))  # x >= 1 contradicts x <= 0

    def test_rejects_malformed_certificates(self):
        rows = [(((0, 1),), 0)]
        self.assertFalse(_certify_farkas_int(rows, {0: 1}, {0: 0}, []))      # missing row multiplier
        self.assertFalse(_certify_farkas_int(rows, {0: 1}, {0: 0}, [1, 0]))  # too many multipliers
        self.assertFalse(_certify_farkas_int(rows, {0: 1}, {0: 0}, [-1]))    # negative multiplier
        self.assertFalse(_certify_farkas_int(rows, {}, {}, [1]))             # no bound for positive residual
        self.assertFalse(_certify_farkas_int(rows, {0: 0}, {0: 0}, [1]))     # bound gives 0, not > 0

    def test_ignores_zero_multipliers(self):
        rows = [(((0, 1),), 0), (((0, 1),), 0)]
        self.assertTrue(_certify_farkas_int(rows, {0: 1}, {0: 0}, [1, 0]))


if __name__ == "__main__":
    unittest.main()
