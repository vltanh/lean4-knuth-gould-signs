# Sign patterns in Knuth's Gould triangle

Suppose people numbered 1, 2 and 3 split into groups. Write the groups in order of
their smallest member. How often does the last group consist of just one person?

| The grouping | Is the last group a single person? |
| --- | --- |
| {1, 2, 3} | No |
| {1, 2}, {3} | Yes |
| {1, 3}, {2} | Yes |
| {1}, {2, 3} | No |
| {1}, {2}, {3} | Yes |

There are five groupings, and three end in a group of one. For $n$ people, the
**Bell number** $B_n$ counts all groupings and the **Gould number** $A_n$ counts those
whose last group has one member. If every grouping is equally likely, the chance of a
one-person last group is $A_n/B_n$. [Knuth’s definition of the Gould numbers](https://www.ioccc.org/2019/ciura/fasc5c.pdf#page=43)

## What Knuth noticed

As the number of people grows, the chance approaches about **59.6347%**. The limiting
fraction is called the Euler–Gompertz constant, written $\delta$. Multiplying the
total number of groupings by $\delta$ gives an estimate for the Gould number. For
three people, the estimate is about $2.982$, just below the actual count of $3$.
For five people, the estimate is about $31.010$, just above the actual count of
$31$. [The proof of the limiting fraction](https://math.sun.ac.za/swagner/gould.pdf)

The error $A_n-\delta B_n$ is positive when the estimate is too low and negative when
it is too high. Knuth noticed that the errors often keep the same sign for several
successive values of $n$, then switch. In the answer to exercise 190 of *The Art of
Computer Programming*, he also drew a triangular table in which the positive and
negative signs form bands. How much of that pattern holds for every row? How long
are the runs down the first column? [Knuth’s discussion of the sign problem](https://doi.org/10.54550/ECA2021V1S1I9)

## How to make the sign table

The counts $A_n$ and $B_n$ are the first entries of two number triangles. Start
row 2 of the Gould triangle with $(1,1)$ and row 2 of the Bell triangle with $(2,1)$.
To make the next row, copy the old leftmost number to the new right end. Fill the
row from right to left. Each new entry is the sum of the old entry in the same
column and the new entry immediately to its right. For example, $(2,1)$ gives
$(5,3,2)$ because the new entries from right to left are $2$, $1+2$, and $2+3$.
[Knuth’s triangle rule](https://www.ioccc.org/2019/ciura/fasc5c.pdf#page=89)

At each position, compare the Gould entry with $\delta$ times the matching Bell
entry. For example, row 4 starts with $9$ versus $\delta\times15$, which gives a
plus. In the third column, $4$ is less than $\delta\times7$, which gives a minus.
Starting at row 2, the first sign in each row is the sign of the original counting error.

| Row | Signs from left to right |
| --- | --- |
| 2 | `- +` |
| 3 | `+ + -` |
| 4 | `+ + - +` |
| 5 | `- - - + +` |
| 6 | `- - + + + -` |
| 7 | `+ + + + - - -` |
| 8 | `+ + + - - - - +` |

## What the repository proves in Lean

### Can the signs keep alternating across a row?

A row has at most two changes from left to right, for any estimating fraction.
Imagine joining the ends of row 4 into a circle. The pluses at its two ends form
a single group. In every row, all the pluses are together and all the minuses
are together when read around the circle. When counting changes, skip entries
that are exactly zero.
[Proof of the row pattern](KnuthGould/Shape.lean) · [Circular sign count](KnuthGould/ExactCycles.lean)

### Which estimating fraction keeps both signs in every row?

The exact limiting fraction $\delta$ is the only choice that gives both signs in
every row from row 2. Pick a smaller fraction and eventually every estimate in a
row is too low. Pick a larger fraction and eventually every estimate is too high.
The proof shows that the ratios of matching entries in row $n$ all lie within
$1/n$ of $\delta$. The smallest and largest ratios in each row give a lower and
an upper bound for it.
[Proof of the unique fraction and ratio bound](research/exact-results.md) · [Lean theorems](KnuthGould.lean)

### How long are the runs down the first column?

If a sign change happens at a large row number $n$, the next change comes about
$\tfrac12\log n$ rows later, where $\log$ is the natural logarithm. For scale,
$\tfrac12\log 10{,}000$ is about $4.6$. The number of changes before row $N$ is
asymptotic to $2N/\log N$. A change is recorded at the first nonzero entry of
the new sign. The proof locates each sufficiently late change near a crossing
of an explicit comparison curve.
[Proof of the run lengths and change count](research/phase-spacing.md) · [Lean theorems](GouldScalarRuns.lean)

### What if we compare each error with a height other than zero?

Draw a horizontal line at any height. A row of errors can cross that line at
most three times. The bound is achieved at height $375$ in row 18. If the
height varies by column according to a polynomial of degree $d$, at most
$d+3$ crossings are possible. Using $5/8$ as the estimating fraction, that
bound is achieved in every degree on row $d+4$, the shortest row with enough
gaps. With the limiting fraction $\delta$, row $d+4$ cannot achieve it.
[Crossing bound](KnuthGould/Interlace.lean) · [Sharp cases](KnuthGould/Sharpness.lean) ·
[Examples at the limiting fraction](KnuthGould/Sharp.lean)

### How big can the errors get relative to the total count?

The relative error in the first column is $|A_n-\delta B_n|/B_n$, the size of
the error as a fraction of all groupings. The largest late excursions have the
same rate of decay whether the estimate is too high or too low. More precisely,
writing $\rho_n=A_n-\delta B_n$, the upper limit of
$$
\frac{(\log n)^2}{n}\log\frac{|\rho_n|}{B_n}
$$
along each strict-sign subsequence is $-2\pi^2$. For any fixed $\varepsilon>0$
and any rate below $-2\pi^2$, every sufficiently late interval
$[N,(1+\varepsilon)N]$ contains an error of each sign above that rate on this scale.
[Proof of the peak rate](research/scalar-amplitude.md) · [Lean theorem](KnuthGould/ScalarPeak.lean) ·
[Peaks in fixed fractional windows](KnuthGould/PeakLower.lean)

## Can we predict every first-column sign?

A formula for the first-column error predicts the printed signs correctly through
row $100{,}000{,}000$, as verified by interval arithmetic. Whether this formula
eventually gets every sign right remains open. So does whether a Gould entry ever
equals $\delta$ times its matching Bell entry exactly. The companion manuscripts
give sharper estimates and bounds on the possible exceptions.
[Interval certificate](research/experiments/contiguous-first-correction.md) ·
[Open questions](research/questions.md) · [Lean verification scope](research/verification.md)

## Reading and checking the proofs

Lean is a proof assistant that checks each formal proof. The paper explains the
arguments in mathematical prose. The Palomar Challenge gives the formal statements,
and the Solution supplies their proofs.
[Paper](docs/paper/knuth-gould-signs.md) · [Challenge](Palomar/Challenge.lean) ·
[Solution](Palomar/Solution.lean)

In the Lean files, `gould n k` and `bell n k` refer to column `k`, starting at zero on
the left, in printed row `n + 2`. The exact limiting fraction is
$\delta=\int_0^\infty e^{-v}/(1+v)\,dv$. The scalar error starts with
$\rho_0=-\delta$ and $\rho_1=1-\delta$. The single entry in Knuth’s printed row 1
has error $-\delta$. [Shared definitions](KnuthGould/Defs.lean)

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

[Credits](docs/CREDITS.md) · [Apache-2.0 license](LICENSE)
