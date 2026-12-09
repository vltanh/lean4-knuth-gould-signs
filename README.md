# Sign patterns in Knuth's Gould triangle, in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-knuth-gould-signs/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-knuth-gould-signs/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

Split $n$ numbered people into nonempty groups and order the groups by their
smallest member. The **Bell number** $B_n$ counts all groupings. The **Gould
number** $A_n$ counts those whose last group has just one person. With three
people, the last group has one person in three of the five possible groupings.
As $n$ grows, the fraction $A_n/B_n$ approaches **59.6347%**.
[Gould and Bell numbers](https://www.ioccc.org/2019/ciura/fasc5c.pdf#page=43) ·
[Proof of the limit](https://math.sun.ac.za/swagner/gould.pdf)

## The Bell and Gould triangles

In both triangles, **row $n$** is the horizontal line for people numbered $1$
through $n$. It has $n$ entries, with **columns $0$ through $n-1$** from left
to right.

```text
                Bell triangle        Gould triangle
column k        0   1   2   3        0   1   2   3
row 2           2   1                1   1
row 3           5   3   2            3   2   1
row 4          15  10   7   5        9   6   4   3
```

For $n\ge2$, the entries count groupings with a restriction. In column $k$,
person 1 must be in a different group from each of the people numbered $2$
through $k+1$. The Bell entry $B_{n,k}$ counts all groupings that satisfy this
rule. The Gould entry $A_{n,k}$ counts those whose last group also has one
person. Column $0$ has no restriction, so its entries are $B_n$ and $A_n$.
[Bell triangle](https://oeis.org/A011971) ·
[Knuth’s interpretation of the Gould entries](https://www.ioccc.org/2019/ciura/fasc5c.pdf#page=178)

Both triangles grow by the same addition rule from row 2. Copy the leftmost
entry of the row above to the right end of the new row. Fill the rest from
right to left, adding the entry directly above to the entry immediately to the
right. In Bell row 4, the $7$ is the $2$ above it plus the $5$ to its right.

## The sign pattern

At each cell, use $t$ times the Bell entry to estimate the Gould entry. The
error $A_{n,k}-tB_{n,k}$ is positive when the estimate is too low and negative
when it is too high. Knuth used the limiting fraction $t=\delta\approx0.596347$,
where $\delta$ is the Euler–Gompertz constant. In row 4, column 2, person 1
must be apart from both 2 and 3. Of the seven groupings that meet that rule,
four have a one-person last group. The estimate $7\delta\approx4.174$ is above
that count, so the cell gets a minus sign. The signs across row 4 are
`+ + - +`. Knuth asked about the patterns of these signs.
[Knuth’s sign table](https://www.ioccc.org/2019/ciura/fasc5c.pdf#page=179) ·
[Knuth’s sign question](https://doi.org/10.54550/ECA2021V1S1I9)

![Positive and negative errors form diagonal bands in the triangle. The first-column signs near row 4000 occur in short runs.](docs/figures/gould-signs.png)

*The left plot shows the sign of each cell’s error. The right plot follows
column $0$, where the error is $\rho_n=A_n-\delta B_n$, as $n$ increases.*

**Across a row.** For any multiplier $t$, Lean proves at most two sign changes
when reading from left to right and skipping exact zeros. If you join the
ends of the row to make a circle, all the pluses are together and all the
minuses are together. At $t=\delta$, every row from row 2 has both signs.

**Down the first column.** A sign change at a large row number $n$ is followed
by the next change about $\tfrac12\log n$ rows later. The number of changes
strictly before row $N$ is asymptotic to $2N/\log N$. Here $\log$ is the natural
logarithm.
[Manuscript (PDF)](docs/paper/main.pdf) · [Markdown source](docs/paper/knuth-gould-signs.md)

## Lean indexing

Lean numbers the rows from zero. `bell n k` and `gould n k` use row `n + 2`
of the printed triangle and the same column `k` as above. For example, row 4,
column 2 is `gould 2 2` in the Gould triangle.

```lean
def residual (t : K) (n k : Nat) : K := gould n k - t * bell n k
```

The scalar error sequence starts with $\rho_0=-\delta$ and $\rho_1=1-\delta$.
From $n=2$ onward, $\rho_n$ is the error at printed row $n$, column $0$.
The sign in Knuth’s printed row 1 comes from $-\delta$.
[Lean definitions](KnuthGould/Defs.lean)

## Results

The Challenge gives the statements in Mathlib’s vocabulary, and the Solution
proves them from the library. The declarations below are in the
`KnuthGouldChallenge` namespace. [Challenge](Palomar/Challenge.lean) ·
[Solution](Palomar/Solution.lean) · [Statement alignment](Palomar/formalization.yaml)

| Question | Answer | Lean declaration |
| --- | --- | --- |
| How often can a row change sign? | Each sign forms at most one block when the ends are joined. At $\delta$, each row has exactly two cyclic changes. | `cyclic_variation`, `critical_cyclic_variation` |
| Which multiplier keeps both signs in every row? | Only $\delta$. In row $n$, all Gould-to-Bell ratios lie within $1/n$ of it. | `unique_mixed_slope`, `uniform_ratio_error` |
| How often can a row cross a horizontal level or a polynomial? | A barrier of degree $d$ permits at most $d+3$ crossings. At multiplier $5/8$, the bound is attained in every degree. At $\delta$, row 18 crosses the horizontal level $375$ three times. | `polynomial_crossing_bound`, `polynomial_crossing_sharp`, `critical_horizontal_crossings` |
| How long does a first-column sign persist? | The gap between successive changes is asymptotic to $\tfrac12\log n$. The count before $N$ differs by a bounded amount from an explicit phase divided by $\pi$. | `scalar_run_spacing`, `scalar_count_asymptotic`, `scalar_phase_count_bounded` |
| How large are the strongest overestimates and underestimates? | On either sign subsequence, the upper limit of $(\log n)^2/n\cdot\log(\lvert\rho_n\rvert/B_n)$ is $-2\pi^2$. Each sufficiently late interval $[N,(1+\varepsilon)N]$ contains peaks of both signs at any lower rate. | `scalar_signed_peak_rate`, `scalar_signed_peak_window` |

## Proof outline

A rise or fall between two entries in a row forces a signed entry in the
corresponding gap of the preceding row. This keeps the circular sign variation
from increasing. Weighted averages of Bell entries shrink the range of ratios
from row to row. A bounded solution of a differential equation identifies the
limiting ratio. Taking differences removes polynomial barriers, and Newton
interpolation constructs examples that attain the bound.

For the first column, the coefficient formula of the generating function
reduces the signs to an oscillating phase with controlled error. Near each
sufficiently late crossing there is at most one integer sample whose sign
the leading approximation leaves undecided. A separate estimate of the mass
of the positive and negative coefficients gives the peak rate.

| Step | Lean files |
| --- | --- |
| Row signs and the limiting fraction | [Shape](KnuthGould/Shape.lean), [Ratios](KnuthGould/Ratios.lean), [Identification](KnuthGould/Identification.lean) |
| Polynomial crossings and exact examples | [Interlace](KnuthGould/Interlace.lean), [Sharpness](KnuthGould/Sharpness.lean), [Sharp](KnuthGould/Sharp.lean) |
| Contour estimate and sign changes | [UpperEstimate](KnuthGould/UpperEstimate.lean), [RunTransfer](KnuthGould/RunTransfer.lean), [GouldScalarRuns](GouldScalarRuns.lean) |
| Signed mass and individual peaks | [MassRate](KnuthGould/MassRate.lean), [CoefficientPeak](KnuthGould/CoefficientPeak.lean), [ScalarPeak](KnuthGould/ScalarPeak.lean) |

## Prior work and open questions

Asakly and coauthors proved the limiting fraction and an exponential bound on
the relative error. Powers proved that the first-column errors oscillate without
bound. [Asakly et al., 2014](https://math.sun.ac.za/swagner/gould.pdf) ·
[Powers, 2026](https://arxiv.org/abs/2606.20721)

Interval arithmetic verifies that the first corrected saddle formula predicts
the printed first-column signs through row $100{,}000{,}000$. It remains open
whether that formula eventually gets every sign right, and whether a Gould
entry ever equals $\delta$ times its matching Bell entry exactly.
[Interval certificate](research/experiments/contiguous-first-correction.md) ·
[Open questions](research/questions.md)

## Verification

Lean and Mathlib are pinned at `v4.35.0-rc2`. The axiom audit covers the proof
library and Solution, and Comparator checks the Challenge against the Solution.
[Verification guide](docs/verification.md)

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=Palomar/comparator.json
```

[Comparator configuration](Palomar/comparator.json) · [Palomar metadata](Palomar/formalization.yaml)

## Layout

```text
KnuthGould/  Triangle definitions, exact proofs and first-column estimates
Palomar/     Challenge, Solution, Comparator configuration and metadata
docs/        Verification guide, figures and credits
docs/paper/  Manuscript PDF and Markdown source
research/    Proof notes and arithmetic replays
scripts/     Axiom audit and shared-definition sync
```

## Credits

The-Anh Vu-Le directs the work. [Credits](docs/CREDITS.md)

## License

[Apache-2.0](LICENSE).
