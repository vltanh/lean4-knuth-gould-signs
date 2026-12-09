"""Compare the first-column phase with certified signs (printed rows 100–10,000)."""

import cmath
import csv
import math
from collections import Counter
from pathlib import Path


def phase_predictions(n):
    target = math.log(n) + 2j * math.pi
    saddle = target - cmath.log(target)
    for _ in range(6):
        saddle -= (saddle + cmath.log(saddle) - target) / (1 + 1 / saddle)

    log_term = n / saddle - n * cmath.log(saddle)
    log_term -= 0.5 * cmath.log(2 * math.pi * n * (1 + saddle))
    correction = -(2 * saddle**4 + 9 * saddle**3 + 16 * saddle**2 + 6 * saddle + 2)
    correction /= 24 * (1 + saddle)**3
    unit = cmath.exp(1j * log_term.imag)
    return -unit.imag, -(unit * (1 + correction / n)).imag


def main():
    path = Path(__file__).with_name("row_signs_10000.csv")
    with path.open(newline="") as rows:
        signs = [(int(row["n"]), int(row["first"])) for row in csv.DictReader(rows)]
    marks = [n for (n, sign), (_, previous) in zip(signs[1:], signs) if sign != previous]
    lengths = Counter(b - a for a, b in zip(marks, marks[1:]) if a >= 9000)
    misses = [[], []]
    for n, sign in signs:
        if n >= 100:
            for errors, prediction in zip(misses, phase_predictions(n)):
                if prediction * sign <= 0:
                    errors.append(n)
    print("Complete runs starting at or above 9000 (length, count):", sorted(lengths.items()))
    print("Leading phase mismatches:", misses[0])
    print("Corrected phase mismatches:", misses[1])


if __name__ == "__main__":
    main()
