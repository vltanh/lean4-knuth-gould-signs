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

## Certified first-column signs through row 20,000

Run the commands below from this directory with GMP, a C++17 compiler, Python 3 and the GNU MPFI runtime on GNU/Linux. The two output files are intermediate certificates. The first contains a dyadic enclosure for $\delta$ with denominator $2^{10500}$. The second contains one strict sign per printed row.

```sh
mkdir -p replay
g++ -std=c++17 -O3 certify_column.cpp -lgmpxx -lgmp -o replay/certify_column
python3 -c 'from certify_delta import delta_interval; print(*delta_interval(10500,8192,25000),sep="\n")' > replay/delta_column.txt
replay/certify_column 20000 10500 < replay/delta_column.txt > replay/first_column.txt
python3 certify_phase.py --column replay/first_column.txt
```

The column replay starts from exact dyadic bounds, propagates interval endpoints by addition and periodically divides all cells by the same power of two. It rounds the lower endpoints down and the upper endpoints up. It fails immediately if the first cell has an ambiguous sign. The SHA-256 digest of the complete output is `f13996bd5c84e69f5d564a7e2ac1cc2a42ee281f6f7e48481591a243754f905d`. The default command `python3 certify_phase.py` compares against the independently certified, checked-in 10,000-row table.

For $\theta\in(0,\pi)$ put $b=2\pi-\theta$, $a=b\cot\theta$. Then $a+\log(b/\sin\theta)$ decreases from $+\infty$ to $-\infty$. Its derivative is $-[(b+\sin\theta\cos\theta)^2+\sin^4\theta]/(b\sin^2\theta)$. For each index $n$, two binary64 proposals are checked with outward-rounded interval arithmetic to bracket the solution at $\log n$. The verifier then evaluates both phase signs using 128-bit MPFI. All 40,000 prediction intervals exclude zero. The leading formula misses printed rows 1, 7, 16, 275 and 18,348. The first correction misses none. Using the scalar initial $\rho_1=1-\delta$ changes its leading mismatch list to 7, 16, 275 and 18,348 and its corrected mismatch list to 1.

For an independent certificate at a selected index, run `python3 certify_scalar.py 275 18348`. This uses the [Dobiński-type derivative series](../series-signs.md) and a geometric tail. It certifies a negative residual at 275 and a positive one at 18,348. To evaluate the higher-order model numerically, run `python3 saddle_sign.py 275 18348` with mpmath. Its displayed margin compares the computed score to the asymptotic flagging threshold. The interval verifiers above supply finite strict-sign certificates.

The finite rational program uses only Python’s standard library. Run `python3 rational_scalar.py 2 7 16` for signs $-,+,+$. Use `--exponential` for the staged rule with at most six undecided rows per block. It tries the larger cutoffs only if earlier ones give an ambiguous interval. The adaptive MPFI series is faster for large individual indices. [Finite rule and counting proof](../series-signs.md).

The standard-library command `python3 check_runs.py` also counts runs directly in the certified signs. All 215 complete runs starting at or above 9,000 have length four (78 runs) or five (137 runs). At index 10,000, the asymptotic run length $\tfrac12\log n$ equals about 4.61.

## First row to attain the height bound

Run `python3 first_three.py`. The script takes a rational enclosure from row 27 and uses exact fractions. It rules out three crossings of **any** horizontal level at the integral slope for all 8,568 ordered quadruples in rows 2–17, then certifies height 375 on row 18. For an alternating quadruple, every proposed low value must be less than every proposed high. A single interval pair in the reverse order rules that orientation out.

## Certified first-column signs through row 100,000,000

Every printed first-column sign agrees with the first corrected formula through row 100,000,000. The two extended ranges had zero disagreements and zero unresolved rows. Their exact counts, sign digests, error estimates and replay commands are in the [contiguous certificate](contiguous-first-correction.md).

## Direct tests on the original integer grid

The local contour verifier integrates the first complex saddle and gives explicit error bounds for the omitted arc and the quadrature. The far-index verifier uses the second-order saddle error bound and needs only a few elementary functions at high precision. Both return an undecided result when their enclosures do not determine a sign. [Local contour proof](../contour-certificate.md) · [Far-index proof](../effective-phase.md).

```sh
python3 certify_local_phase.py 18348 20001 1000000
python3 certify_far_phase.py --pow2 10000 --offset 1131
python3 certify_far_phase.py --pow2 10000 --offset 1132
```

The last two commands certify a positive and then a negative residual at successive integers. The [near-crossing example](../near-grid.md) gives a row where the first corrected score has magnitude below $2^{-500}$. These examples use the original integer grid.

To compare the first prediction with the actual residual using a growing number of corrections, run the commands below. The verifier uses outward-rounded MPFI intervals. It prints both signs whenever it certifies agreement or disagreement, and prints `?` for an undecided row. The first command returns negative agreement at order two. The second returns negative agreement at order three. The [algorithm and counting proof](../deciding-the-first-correction.md) bounds the number of undecided comparisons.

```sh
python3 certify_phase_comparison.py --pow2 1500 --offset 93
python3 certify_phase_comparison.py --pow2 32000
```
