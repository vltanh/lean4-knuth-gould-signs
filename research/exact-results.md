# Proofs for the exact results

## A row transform that diminishes variation

In zero-based column order, write $x$ for a row of length $n$. The next row satisfies

$$
y_i=x_0+\sum_{j=i}^{n-1}x_j,\qquad y_n=x_0.
$$

If $a<b$ and $y_a>y_b$, the gap $[a,b)$ contains a positive old entry, since $y_a-y_b$ is the sum over that gap. A rise gives a negative old entry. Thus disjoint gaps give ordered, distinct witnesses.

The closing gap on the circle needs care. Suppose $2r$ selected new entries alternate strictly, starting positive and ending negative. The $2r-1$ interior gaps give old witnesses with signs $+,-,\ldots,+$. If $x_0<0$, column zero is available before the first witness. If $x_0\ge0$, the rise from the last selected negative value to $y_n=x_0$ gives a negative witness after the last interior gap. Negating the row gives the other orientation. Hence a step cannot increase cyclic sign variation, for arbitrary seed rows. Ties require no perturbation. Starting with two cells rules out four alternating samples in every later row. Linearity lets us apply this to every $A-tB$.

## A single critical slope and a quantitative error bound

Let $q_k=A_k/B_k$ in an old row. Every Bell entry is positive, with the largest at column zero. The new ratio at $i$ is a weighted average of the old seed ratio $q_0$ and the ratios $q_j$ for $j\ge i$, with corresponding Bell entries as weights. The seed alone gets at least $1/(n+1)$ of the mass, since there are at most $n+1$ summands and none exceeds $B_0$. Consequently an enclosure $[L,U]$ propagates to

$$
\left[\frac{q_0+nL}{n+1},\frac{q_0+nU}{n+1}\right].
$$

Starting with $[1/2,1]$ in row 2 yields nested rational enclosures of width exactly $1/n$. Their intersection is a single real number $c$, and $|q_k-c|\le1/n$ uniformly in the row. Every actual ratio hull contains $c$, since it contains all later ratios. No row is constant in ratio. If a row of $A-tB$ vanished identically, differencing adjacent entries would force every preceding row to vanish, including the incompatible seed $(1-2t,1-t)$. After two steps each output ratio assigns positive weight to **every** input column through the intermediate seed. The new hull therefore lies strictly inside the old one. In particular each row has a ratio strictly below $c$ and one strictly above. For $n>1/|t-c|$, every residual has the sign of $c-t$. These statements prove uniqueness with no appeal to oscillation or rounding.

## Identification with the integral by an ordinary differential equation

Set $K(x)=\exp(1-e^x)$, $H(x)=\int_0^xK(y)\,dy$, and $\delta=\lim_{x\to\infty}H(x)$. The limit exists because $H$ increases and $H+K$ decreases on $[0,\infty)$. For $f=(H-\delta)/K$ these inequalities give $-1\le f\le0$ on the half-line. Differentiation gives $f'=1+e^x f$ and $f(0)=-\delta$.

The finite system underlying the proof can be read directly from the recurrence. Index the columns here **from the right**, starting at zero. Put $v_{2,0}=e^xf'$, $v_{2,1}=e^x(f'+f)$ and, for $0\le j\le n$, set

$$
v_{n+1,j}=e^x v_{n,n-1}+\sum_{i<j} v_{n,i}.
$$

At $x=0$ these are exactly the reversed residuals at slope $\delta$. Product differentiation for the seed, then induction on the row and column, gives $v'_{n,j}=v_{n+1,j+1}$. In particular $v_{n,n-1}=f^{(n)}$. If a whole row starts strictly positive, this system keeps every component at least as large as its positive initial value. Indeed the displayed expression for each derivative is positive throughout the positive orthant. On every short interval inside that orthant the components increase, so continuity precludes a first exit. The same argument works after a global sign reversal.

This would bound $f^{(n)}$ away from zero on one side for all $x\ge0$. Repeated applications of the mean value theorem then contradict boundedness of $f$. Thus $\delta$ admits no strictly single-signed row. Every off-critical slope does admit such a row, proving $\delta=c$. This also identifies the ratio limit without using a saddle estimate or an external convergence theorem.

## Polynomial barriers

If a row minus a barrier $P$ changes sign across indices $a<b$, the sum of its first differences on $[a,b)$ has a strict sign. Pick a witness in the gap. Consecutive changes yield alternating witnesses for the preceding row minus the new barrier $P(k)-P(k+1)$. Applying this $d+1$ times kills any polynomial of degree $d$. The remaining row admits at most two changes, hence the original row admits at most $d+3$. In shorter rows the number of available gaps already gives the bound.

On row 4 the four pairs $(A,B)$ are $(9,15),(6,10),(4,7),(3,5)$. At slope $8/13$ and height $-5/26$, multiplying the signed deviations by 26 gives $(-1,1,-3,3)$. The bound of three for a horizontal barrier is therefore sharp. It is also attained at the actual integral slope. On row 18, columns 1, 2, 17 and 18 lie alternately above, below, above and below 375. The earlier rows suffice to compute these four pairs of integers, and row 27 gives a rational enclosure narrow enough to prove the comparisons.


### Sharpness in every degree

Fix $t=5/8$ and let $m=d+1$. Row 3 has residuals $(-1/8,1/8,-1/4)$. Start with the alternating vector $y_j=(-1)^{j+1}/2^{d+4}$ for $0\le j\le d+3$. Add $(-1)^{d+4}/8$ to its last entry. This increases its magnitude and preserves every sign. Use the difference $Dg(j)=g(j)-g(j+1)$. On the unmodified alternating vector each difference doubles the amplitude, so $D^m y$ begins $(-1/8,1/8,-1/8)$. Only its last coordinate sees the endpoint correction. Its coefficient is $(-1)^m$, giving the corrected value $-1/4$. Thus $D^m y$ is exactly the width-three residual row. Applying the triangle recurrence $m$ times shows that $D^m(R_{d+4}-y)=0$ on its whole domain of three indices.

Newton interpolation now supplies a polynomial $P$ of degree at most $d$ that agrees with $R_{d+4}-y$ at every column. Indeed, interpolate at the first $d+1$ columns. The vanishing $(d+1)$st difference determines each subsequent value from its predecessors. The row minus this polynomial is $y$ and alternates at all $d+3$ gaps. For $d>0$ the crossing bound at degree $d-1$ forces the degree to be exactly $d$. No shorter row has enough gaps.

At the Euler–Gompertz slope the minimal row behaves differently. Rows 2 and 4 give $1/2<\delta<3/5$ by strict interiority (the largest ratio in row 4 is $3/5$). Consequently the three values in row 3 have signs $+,+,-$. If all $d+4$ cells in the minimal row alternated across the polynomial, every successive row of first differences would alternate too. After $d+1$ differences the polynomial vanishes and row 3 would alternate, a contradiction. Thus at the actual slope any extremizing example must occur strictly later than row $d+4$.

## Lean entry points

| File | Mathematical role |
| --- | --- |
| `KnuthGould/Shape.lean` | Actual triangles, the gap lemma and cyclic variation diminution at every slope |
| `KnuthGould/Interlace.lean` | Disjoint gap witnesses, polynomial barriers and rational sharpness |
| `KnuthGould/Ratios.lean` | Quantitative nested enclosures, strict bracketing, uniqueness and uniform convergence |
| `KnuthGould/Mixed.lean` | Equality of the two column conventions and the single-sign alternative for off-critical parameters |
| `KnuthGould/Integral.lean` | Convergent Euler–Gompertz integral, bounded solution and its differential equation |
| `KnuthGould/Classical.lean` | Change of variables to the usual exponential integral and convergence of its truncations |
| `KnuthGould/Flow.lean` | Finite jet system, derivatives and exact initial data |
| `KnuthGould/Positive.lean`, `KnuthGould/Growth.lean` | Preservation of positive lower bounds and the bounded-derivative contradiction |
| `KnuthGould/Identification.lean` | Equality of the critical slope and the integral |
| `KnuthGould/Certificate.lean` | Single-row integer certificates for rational bounds |

The two explicit sharpness modules are `KnuthGould/Sharp.lean` (height 375 at the integral slope) and `KnuthGould/Sharpness.lean` (every polynomial degree at slope 5/8).
