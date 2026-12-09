"""Exercise both saddle fallback triggers independently of Newton convergence."""

import unittest
from unittest.mock import patch

import certify_phase_comparison as phase


class SaddleFallbackTest(unittest.TestCase):
    def test_failed_and_overwide_proposals(self):
        n = phase.Ball(128, 2**40)
        expected = phase.enclose_saddle(n)
        wide = phase.between(phase.Ball(128, 1), phase.Ball(128, 2))
        tolerance = 1/phase.Ball(128, 2**64)
        for proposal in ({"side_effect": ArithmeticError()}, {"return_value": (wide,)*3}):
            with self.subTest(proposal=proposal), patch.object(phase, "enclose_saddle", **proposal):
                with patch.object(phase, "bisect_saddle", wraps=phase.bisect_saddle) as fallback:
                    got = phase.tight_saddle(n)
                    fallback.assert_called_once_with(n)
                for interval, reference in zip(got, expected):
                    width = (interval-interval).upper_point()
                    self.assertEqual(phase.sign_or_unknown(interval - reference), 0)
                    self.assertEqual(phase.sign_or_unknown(tolerance - width), 1)


if __name__ == "__main__":
    unittest.main()
