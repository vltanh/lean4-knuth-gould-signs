# Sign patterns in Knuth's Gould triangle

Knuth asked about the signs in the Gould-number table accompanying
exercise 190 of §7.2.2.1 of *The Art of Computer Programming*. What patterns can the
signs form across a row? How often do they change down the first column?
[Knuth interview](https://doi.org/10.54550/ECA2021V1S1I9)

## Setting

The Gould and Bell triangles start at printed row 2 with $(1,1)$ and $(2,1)$.
To form the next row, copy the old leftmost entry to the new right endpoint.
Fill the rest from right to left, summing the old entry in the same column and
the new entry immediately to its right. Write $A_{n,k}$ and $B_{n,k}$ for the
entries in printed row $n$, with columns $0\le k<n$.

The table records signs of the residual $R_{n,k}(t)=A_{n,k}-t B_{n,k}$ at the
Euler–Gompertz constant
$$
\delta=\int_0^\infty \frac{e^{-v}}{1+v}\,dv\approx 0.59635.
$$
For example, the Gould and Bell entries in row 4 are $(9,6,4,3)$ and $(15,10,7,5)$.
At $t=\delta$ the signs are $+,+,-,+$. Reading left to right gives two changes.
Reading cyclically joins the positives at the two ends into one block. Throughout,
sign changes are counted after zero entries are skipped.
[Shared definitions](KnuthGould/Defs.lean)

## What the repository proves in Lean

### How many times can a row change sign?

At every real slope $t$, each sign occupies at most one block in cyclic order.
A row with both signs has exactly two cyclic changes. Its linear count is one if
the first and last surviving signs differ, and two if they agree.
[Sign variation](KnuthGould/Shape.lean) · [Exact cyclic count](KnuthGould/ExactCycles.lean)

### Which slope gives both signs in every row?

The unique slope giving both signs in every row from row 2 is $t=\delta$. The smallest and
largest values of $A_{n,k}/B_{n,k}$ in each row strictly bracket $\delta$, and
every ratio is within $1/n$ of it. Thus for any other slope, all sufficiently
late rows have the single sign of $\delta-t$.
[Ratio bounds and identification](research/exact-results.md) · [Lean theorems](KnuthGould.lean)

### How often can a row cross a level or a polynomial?

For a polynomial $P$ of degree $d$, the signs of $R_{n,k}(t)-P(k)$ have at most
$\min(n-1,d+3)$ changes from left to right. At $t=5/8$, rational polynomials attain
$d+3$ crossings on row $d+4$ for every degree. At $t=\delta$, that shortest possible
row cannot attain the bound. For a horizontal level at $t=\delta$, row 18 crosses
height 375 three times.
[Crossing bound](KnuthGould/Interlace.lean) · [Sharpness](KnuthGould/Sharpness.lean) ·
[Integral-slope results](KnuthGould/Sharp.lean)

### How often does the first column switch sign?

Let $\rho_n=R_{n,0}(\delta)$ for $n\ge2$. Mark each change at the first nonzero
term of the new sign. The gap from a mark at index $n$ to the next mark is
asymptotic to $\tfrac12\log n$. If $S(N)$ counts the marks strictly below $N$,
then $S(N)\sim 2N/\log N$. More precisely, an explicit saddle phase $\Phi$
satisfies $S(N)=\Phi(N)/\pi+O(1)$.
[Spacing proof](research/phase-spacing.md) · [Lean theorems](GouldScalarRuns.lean)

### How large are the positive peaks and negative troughs?

Write $B_n=B_{n,0}$. On each of the positive and negative subsequences of $\rho_n$,
the upper limit of
$$
\frac{(\log n)^2}{n}\log\frac{|\rho_n|}{B_n}
$$
is $-2\pi^2$. For any $\varepsilon>0$ and any rate below $-2\pi^2$, every
sufficiently late interval $[N,(1+\varepsilon)N]$ contains an excursion of
each sign above that rate.
[Amplitude proof](research/scalar-amplitude.md) · [Lean peak theorem](KnuthGould/ScalarPeak.lean) ·
[Multiplicative windows](KnuthGould/PeakLower.lean)

## Can an explicit rule predict every first-column sign?

Interval certificates verify that the first corrected saddle formula gives the printed
signs through row $100{,}000{,}000$. Whether the formula is eventually exact on the
integer grid remains open. So does whether any triangle entry is exactly zero at
$t=\delta$. The companion manuscripts give higher-order contour estimates,
exceptional-set bounds and a 2-adic zero bound.
[Interval certificate](research/experiments/contiguous-first-correction.md) ·
[Open questions](research/questions.md) · [Lean verification scope](research/verification.md)

## Reading and checking the proofs

The manuscript gives the mathematical arguments. The Palomar Challenge states the
theorems and the Solution links them to the Lean library. Lean row `n` means printed
row `n + 2`. The scalar sequence starts with $\rho_0=-\delta$ and $\rho_1=1-\delta$.
Knuth's printed row 1 contains $-\delta$.
[Paper](docs/paper/knuth-gould-signs.md) · [Challenge](Palomar/Challenge.lean) ·
[Solution](Palomar/Solution.lean)

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=Palomar/comparator.json
python3 research/experiments/first_three.py
```

Lean and Mathlib are pinned at `v4.35.0-rc2`. The axiom audit covers the library
and Solution, including private declarations. Comparator uses Bubblewrap and NanoDa.
The numerical certificates have separate replay instructions.
[Registry metadata](Palomar/formalization.yaml) · [Comparator configuration](Palomar/comparator.json) ·
[Certificate replays](research/experiments/README.md)

## Prior work

Asakly and coauthors identified the first-column Gould-to-Bell ratio limit and
proved an exponential error bound. Powers proved that the scalar errors oscillate
without bound using the opposite residual sign convention.
[Asakly et al., 2014](https://math.sun.ac.za/swagner/gould.pdf) ·
[Powers, 2026](https://arxiv.org/abs/2606.20721)

[Credits](docs/CREDITS.md) · [Apache-2.0 license](LICENSE)
