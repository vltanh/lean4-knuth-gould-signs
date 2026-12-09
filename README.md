# Sign patterns in Knuth's Gould triangle, in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-knuth-gould-signs/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-knuth-gould-signs/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

Split numbered people into groups and order the groups by their smallest member.
How often does the last group have just one person? With three people, this
happens in three of the five possible groupings. As the number of people grows,
the fraction approaches **59.6347%**. [Gould and Bell numbers](https://www.ioccc.org/2019/ciura/fasc5c.pdf#page=43) ·
[Proof of the limit](https://math.sun.ac.za/swagner/gould.pdf)

Use that percentage to estimate how many groupings have a one-person last group.
With three people the estimate is about $2.982$, just below the actual count of
$3$. With five people it is about $31.010$, just above the actual count of $31$.
Donald Knuth tabulated the signs of these errors and asked about the patterns
they form. [Knuth’s sign question](https://doi.org/10.54550/ECA2021V1S1I9)

Lean proves **at most two sign changes across any row** and gives the spacing
and size of the oscillations down the first column.
[Manuscript (PDF)](docs/paper/main.pdf) · [Markdown source](docs/paper/knuth-gould-signs.md)

![At left, the first rows of the triangle show diagonal bands of blue positive cells and gold negative cells. At right, the first-column signs around row 4000 switch in short runs.](docs/figures/gould-signs.png)

*The triangle groups nearby signs into bands. Down the first column, each dot is
one row and the height of the dot shows its sign.*

## The sign pattern

**Across a row.** Skip exact zeros and imagine joining the ends of the row
to make a circle. All the pluses are together and all the minuses are together,
whatever estimating multiplier is used. At the limiting fraction, every row
from row 2 has both signs.

**Down the first column.** A sign change at a large row number $n$ is followed
by the next change about $\tfrac12\log n$ rows later. The number of changes
strictly before row $N$ is asymptotic to $2N/\log N$. Here $\log$ is the natural
logarithm.

## Definitions

The **Bell number** $B_n$ counts all groupings of $n$ numbered people. The
**Gould number** $A_n$ counts those whose last group has one person. For three
people, the last group is a singleton in `{1,2}, {3}`, `{1,3}, {2}` and
`{1}, {2}, {3}`. The other groupings are `{1,2,3}` and `{1}, {2,3}`.

The two counts occur on the left edge of the Bell and Gould triangles. Row 2
starts with $(2,1)$ for Bell and $(1,1)$ for Gould. For either triangle, copy
the old leftmost entry to the new right endpoint. Fill from right to left by
adding the old entry directly above to the new entry immediately to the right.
For example, $(2,1)$ gives $(5,3,2)$.

Write $A_{n,k}$ and $B_{n,k}$ for the entries in printed row $n$, with columns
starting at zero. At an estimating multiplier $t$, the error at a position is
$A_{n,k}-t B_{n,k}$. Knuth’s multiplier is the Euler–Gompertz constant
$\delta=\int_0^\infty e^{-v}/(1+v)\,dv$. Row 4 has Gould entries $(9,6,4,3)$
and Bell entries $(15,10,7,5)$, giving signs `+ + - +` at $t=\delta$.

```lean
def residual (t : K) (n k : Nat) : K := gould n k - t * bell n k
```

Lean row `n` denotes printed row `n + 2`. From printed row 2 onwards,
the leftmost error is the scalar error $\rho_n=A_n-\delta B_n$.
The scalar sequence starts with $\rho_0=-\delta$ and $\rho_1=1-\delta$.
Knuth’s printed row 1 contains $-\delta$. [Lean definitions](KnuthGould/Defs.lean)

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
