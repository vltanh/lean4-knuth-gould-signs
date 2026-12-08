"""Exact finite certificate for the first three crossings of any height at delta."""
from fractions import Fraction
from itertools import combinations


def next_row(entries):
    result = [*entries, entries[0]]
    for i in reversed(range(len(entries))):
        result[i] += result[i + 1]
    return result


def main():
    gould, bell = [1, 1], [2, 1]
    rows = {}
    for n in range(2, 28):
        rows[n] = list(zip(gould, bell))
        gould, bell = next_row(gould), next_row(bell)

    lower = Fraction(59634736232, 10**11)
    upper = Fraction(59634736233, 10**11)
    assert all(lower < Fraction(a, b) < upper for a, b in rows[27])

    def residual_intervals(n):
        return [(a - b * upper, a - b * lower) for a, b in rows[n]]

    count = 0
    for n in range(2, 18):
        for a, b, c, d in combinations(residual_intervals(n), 4):
            count += 1
            for lows, highs in (([a, c], [b, d]), ([b, d], [a, c])):
                # If the proposed lows were all below a horizontal level and
                # the highs all above, every low would be less than every high.
                assert any(lo[0] >= hi[1] for lo in lows for hi in highs)
    row = residual_intervals(18)
    assert min(row[0][0], row[16][0]) > 375
    assert max(row[1][1], row[17][1]) < 375
    print(f"Excluded both orientations on {count} quadruples in rows 2–17.")
    print("Row 18 crosses height 375 three times at the integral slope.")


if __name__ == "__main__":
    main()
