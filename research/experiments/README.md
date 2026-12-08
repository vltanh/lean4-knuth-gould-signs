# Replaying the sign checks

The integer programs require a C++17 compiler, GMP and its C++ headers. Use a fresh output directory for each replay. The verifier writes `row_signs.csv` and `samples.csv` in its current directory.

## A certificate from the triangle itself

```sh
# Run from research/experiments.
g++ -std=c++17 -O3 hull_bracket.cpp -lgmpxx -lgmp -o hull_bracket
g++ -std=c++17 -O3 verify.cpp -lgmpxx -lgmp -o verify
mkdir -p replay
(cd replay && ../hull_bracket 11000 5000 > delta_interval.txt && ../verify 10000)
cmp replay/row_signs.csv row_signs_10000.csv
```

The first program constructs one complete pair of positive integer rows. With $D=2^{5000}$, it takes the smallest floor of $D A/B$ and the largest ceiling over that row. Strict interiority of the critical slope proves $L/D<\delta<U/D$. The second program propagates the integer endpoints $DA-UB$ and $DA-LB$. A positive lower endpoint or a negative upper endpoint certifies a sign. An interval containing zero is counted as ambiguous. The status and CSV columns refer to nonzero signs in printed column order.

The row-11,000 run certified all **50,005,000** cells through row 10,000. Row 1 had no change. Of the remaining rows, 2,368 had one change and 7,631 had two. No interval was ambiguous. The SHA-256 digest of the checked-in CSV is `21965926144624d9d2e437b790feafa2e7a7afdcf14935b59f6e99e7b13af1ea`. The dyadic interval from row 11,000 has width below $2^{-4170}$.

Row 6,000 already suffices to reproduce every row summary through row 5,000. Only for the optional floating-point magnitude samples does the historical `verify.cpp` assume that the input denominator is $2^{5000}$.

## Earlier analytic enclosure and phase comparison

```sh
# Run from research/experiments after compiling verify.
python3 certify_delta.py
mkdir -p replay-analytic
cp delta_interval.txt analyze.py replay-analytic/
(cd replay-analytic && ../verify 5000 && python3 analyze.py)
```

The Python enclosure uses rational series and directed integer rounding. Its interval has width $2^{-5000}$. The first 5,000 rows contain 12,502,500 cells, with zero ambiguous signs. Row 1 is negative, 1,265 rows have one linear change, and 3,734 have two. The two independent enclosures produced identical row summaries. The optional comparison uses NumPy, SciPy and pandas. Across first-column indices 100 through 5,000, the leading phase misses index 275 and the first corrected phase has no observed mismatch. Lambert W evaluation in this comparison uses floating point.

## Certified saddle signs through row 10,000

Run `python3 certify_phase.py` with the GNU MPFI runtime library on GNU/Linux. The verifier checks 9,901 first-column indices, from 100 through 10,000 inclusive. The leading Gaussian formula disagrees only at index 275. Including the first saddle correction gives the correct sign at every tested index. Every one of the 19,802 prediction intervals excludes zero.

For each index $n$, set $b=2\pi-\arctan(1/u)$ and $a=ub$. The function $a+\tfrac12\log(a^2+b^2)$ increases strictly for $u>0$. The script uses binary64 to propose two positive dyadic endpoints, then verifies with 128-bit outward-rounded interval arithmetic that the function lies strictly below $\log n$ at the left endpoint and strictly above it at the right. This brackets the unique first upper saddle $s=a+ib$. The script evaluates both phase formulas on the resulting interval and compares their strict signs with the integer certificate.

The standard-library command `python3 check_runs.py` also counts runs directly in the certified signs. All 215 complete runs starting at or above 9,000 have length four (78 runs) or five (137 runs). At index 10,000, the asymptotic run length $\tfrac12\log n$ equals about 4.61.

## First row to attain the height bound

Run `python3 first_three.py`. The script takes a rational enclosure from row 27 and uses exact fractions. It rules out three crossings of **any** horizontal level at the integral slope for all 8,568 ordered quadruples in rows 2–17, then certifies height 375 on row 18. For an alternating quadruple, every proposed low value must be less than every proposed high. A single interval pair in the reverse order rules that orientation out.
