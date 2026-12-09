# Sign patterns in Knuth's Gould triangle

**Theorem.** For any real multiplier of the Bell triangle, subtracting that multiple
from the Gould triangle gives at most one circular block of each strict sign per row.
The Euler–Gompertz constant is the unique multiplier giving both signs in every row
of width at least two. A polynomial barrier of degree $d$ allows at most $d+3$ linear
crossings, with equality attained in every degree. In the first column the gap between
successive sign changes near row $n$ is asymptotic to $\tfrac12\log n$. For each sign,
the sharp normalized logarithmic peak rate relative to the Bell numbers is $-2\pi^2$.

Knuth asked about the bands of pluses and minuses in his table and the runs of a
single sign down its first column. A gap argument gives the row theorem. Finite
differences handle polynomial barriers, and a complex saddle estimate tracks the
changes in the first column.
[Knuth’s discussion](https://doi.org/10.54550/ECA2021V1S1I9)

![Signs across the Gould triangle and down its first column. Blue denotes a positive error and gold a negative error.](../figures/gould-signs.png)

## The triangles and the sign question

The Bell number $B_n$ counts the ways of splitting $n$ numbered people into nonempty
groups. Order the groups by their smallest member. The Gould number $A_n$ counts
the groupings whose final group contains just one person. For three people there
are five groupings, and three end in a single person. Asakly, Blecher, Brennan,
Knopfmacher, Mansour and Wagner showed that $A_n/B_n$ tends to the Euler–Gompertz
constant $\delta\approx0.596347$. The sign of $A_n-\delta B_n$ tells whether the
estimate $\delta B_n$ is too low or too high. Knuth posed the sign question in
exercise 190 of §7.2.2.1 of *The Art of Computer Programming*.
[Knuth, exercises 188–190](https://www.ioccc.org/2019/ciura/fasc5c.pdf#page=89) ·
[Asakly et al., 2014](https://math.sun.ac.za/swagner/gould.pdf)

Write $A_{n,k}$ and $B_{n,k}$ for the Gould and Bell entries in printed row $n\ge2$,
with columns $0\le k<n$ from left to right. Their row-two seeds are $(1,1)$ and $(2,1)$.
For either triangle a row $x$ of width $n$ gives the row $y$ of width $n+1$ by
$$
y_i=x_0+\sum_{j=i}^{n-1}x_j,\qquad 0\le i\le n.
$$
For example, row four is $(9,6,4,3)$ for Gould and $(15,10,7,5)$ for Bell.
In Lean, printed row $n$ has index $n-2$. Put $R_{n,k}(t)=A_{n,k}-t B_{n,k}$.
A strict change is a transition between adjacent signs after zeros are deleted. The cyclic
count includes the transition from the last sign back to the first. The scalar sequence
$\rho_n$ is $R_{n,0}(\delta)$ for $n\ge2$, with $\rho_0=-\delta$ and
$\rho_1=1-\delta$. Knuth's single printed entry in row one is $-\delta$.
[Shared definitions](../../KnuthGould/Defs.lean)

## Circular signs and the critical slope

**Row sign theorem.** For every real $t$, each strict sign of $R_{n,k}(t)$ occupies at most
one circular block after zeros are deleted. Exactly two cyclic changes occur in every row
$n\ge2$ at the unique slope
$$
\delta=\int_0^\infty e^{1-e^x}\,dx=\int_0^\infty \frac{e^{-v}}{1+v}\,dv .
$$
The ratio hull in every row strictly brackets $\delta$, and all its entries satisfy
$$
\left|\frac{A_{n,k}}{B_{n,k}}-\delta\right|\le\frac{1}{n}.
$$
For $t\ne\delta$, all sufficiently late entries have the strict sign of $\delta-t$.
[Variation](../../KnuthGould/Shape.lean) · [Ratio bounds](../../KnuthGould/Ratios.lean) ·
[Public row theorems](../../KnuthGould.lean)

For $a<b$, the difference $y_a-y_b=\sum_{a\le i<b}x_i$ shows that a drop in $y$
forces a positive old entry in the gap, and a rise forces a negative one. An even alternating
sample of $y$ starting positive gives an odd alternating sequence of witnesses in $x$
starting and ending positive. If $x_0<0$, prepend that entry. Otherwise the rise from
the last selected entry of $y$ to $y_n=x_0$ gives a negative witness at the end.
Negation handles the other orientation. Thus a step cannot increase cyclic variation,
and the width-two seed rules out four strict alternating samples at every slope.
When both signs occur, the cyclic count is two and the linear count is one or two.
The first and last surviving signs determine the parity of the linear count.

Write $q_i=A_{n,i}/B_{n,i}$. A new ratio is an average of the seed ratio $q_0$ and
the suffix ratios, weighted by the corresponding Bell entries. Each Bell entry is at most
the leftmost one. Since the seed receives at least $1/(n+1)$ of the weight, a row
enclosure $[L,U]$ propagates to
$$
\left[\frac{q_0+nL}{n+1},\frac{q_0+nU}{n+1}\right].
$$
Starting from $[1/2,1]$ gives nested rational enclosures of width $1/n$ with unique
limit $c$. The actual ratio hull of any row contains all later ratios. Two steps assign
positive weight to every column through the intermediate seed. The resulting hull lies
strictly inside the original hull since a constant ratio in any row would give an
identically zero residual row, which by differencing would force the incompatible seeds
to vanish at the same slope. Thus $c$ is strictly inside every hull. The uniform error
and eventual sign assertions follow from the shrinking enclosures.
[Detailed row proof](../../research/exact-results.md)

To identify $c$, put $K(x)=e^{1-e^x}$, $H(x)=\int_0^x K(v)\,dv$ and
$\delta=\lim_{x\to\infty}H(x)$. On $[0,\infty)$, $H$ increases and $H+K$
decreases. Hence $f=(H-\delta)/K$ is between $-1$ and $0$. It solves
$f'=1+e^x f$ with $f(0)=-\delta$. The substitution $v=e^x-1$ gives the
second integral in the theorem.
[Bounded solution](../../KnuthGould/Integral.lean) ·
[Change of variables](../../KnuthGould/Classical.lean)

Index the columns from the right for the differential system. Start with
$v_{2,0}=e^xf'$ and $v_{2,1}=e^x(f'+f)$, and set
$$
v_{n+1,j}=e^xv_{n,n-1}+\sum_{i<j}v_{n,i}.
$$
At $x=0$ these are the reversed residual rows at slope $\delta$. The product rule
on the seed, followed by induction, gives $v'_{n,j}=v_{n+1,j+1}$, with
$v_{n,n-1}=f^{(n)}$. If a row starts strictly positive, its derivatives are positive
throughout the positive orthant. The components increase there, so continuity precludes a
first exit. The argument also applies to the negated row. A strictly single-signed row
would bound $f^{(n)}$ away from zero on one side for all $x\ge0$. Repeated applications
of the mean value theorem contradict boundedness of $f$. Every slope other than $c$
produces such a row, so $\delta=c$.
[Differential system](../../KnuthGould/Flow.lean) · [Identification](../../KnuthGould/Identification.lean)

## Polynomial barriers

**Crossing theorem.** For any slope $t$ and polynomial $P$ of degree $d$, the signs of
$R_{n,k}(t)-P(k)$ have at most $\min(n-1,d+3)$ linear crossings. A rational
polynomial of degree $d$ attains $d+3$ at slope $5/8$ in row $d+4$, the shortest
possible row. At slope $\delta$, row $d+4$ cannot attain the bound. At that same
slope, row 18 attains three crossings of the horizontal level 375.
[Bound](../../KnuthGould/Interlace.lean) · [Interpolation](../../KnuthGould/Sharpness.lean) ·
[Integral-slope witnesses](../../KnuthGould/Sharp.lean)

Use $Dg(i)=g(i)-g(i+1)$. As in the gap argument, consecutive excursions of the
row minus a barrier give witnesses of alternating signs in its difference. A
difference loses at most one crossing. The difference of a residual row is its parent,
and $D^{d+1}P=0$. After $d+1$ differences the parent row has at most two linear
crossings. When the required parent rows do not exist, the number of gaps in the original
row gives the bound.

At slope $5/8$ the row-three residual is $(-1/8,1/8,-1/4)$. On row $d+4$, put
$y_k=(-1)^{k+1}/2^{d+4}$ and add $(-1)^{d+4}/8$ to its last entry. All signs
are preserved. Each difference of the alternating part doubles the amplitude. The
correction affects only the last entry of $D^{d+1}y$, and the resulting width-three
vector is the row-three residual. Thus $D^{d+1}(R_{d+4}(5/8)-y)=0$ on its domain.
The rational Newton interpolant $P$ at the first $d+1$ columns agrees with
$R_{d+4}(5/8)-y$ across the row because the vanishing difference determines
each subsequent value. Its degree is at most $d$. If $d>0$, the crossing bound
at degree $d-1$ forces degree $d$.

The integral-slope hulls give $1/2<\delta<3/5$, so row three has signs $(+,+,-)$.
Full alternation on row $d+4$ would propagate through $d+1$ differences and
force that row-three residual to alternate. For the separate horizontal witness,
row 27 brackets $\delta$ between $59634736232/10^{11}$ and
$59634736233/10^{11}$. Substituting the appropriate endpoints at columns
$0,1,16,17$ of row 18 certifies the residual signs $+,-,+,-$ about height 375.
The rational replay also excludes three crossings of any horizontal level on printed
rows 2 through 17. [Finite certificate](../../research/experiments/first_three.py)

## The first-column saddle and spacing of sign changes

**Spacing theorem.** Let $m_j$ be the successive first-column change marks, each at the
first nonzero term bearing the new sign. Let $S(N)$ count marks strictly below $N$.
For the phase $\Phi$ defined below,
$$
m_{j+1}-m_j\sim\tfrac12\log m_j,\qquad
S(N)=\frac{\Phi(N)}{\pi}+O(1),\qquad S(N)\sim\frac{2N}{\log N}.
$$
[Lean spacing and count](../../GouldScalarRuns.lean)

The entire exponential generating function $F(z)=\sum_{n\ge0}\rho_nz^n/n!$ satisfies
$F'=1+e^zF$, $F(0)=-\delta$. Multiplying by $e^{-e^z}$ gives a primitive
of $e^{-e^z}$. Its increment under $z\mapsto z+2\pi i$ is $2\pi i$ by
the residue of $e^{-w}/w$ after $w=e^z$. Thus
$$
F(z+2\pi k i)=F(z)+2\pi k i e^{e^z}.
$$
On the principal strip, where $z=X+iy$ and $|y|\le\pi$, the vertical integral
kernel has modulus at most one because $\cos y\le\cos v$ between $0$ and $y$.
The real solution is bounded by one for $X\ge0$, and integrating back from zero
gives $|F(X)|\le1+|X|$ for $X<0$. Hence $|F(z)|\le1+|X|+|y|$ on the strip.
[Entire generating function](../../KnuthGould/Entire.lean) ·
[Strip bounds and translation](../../KnuthGould/Localization.lean)

For large real $x$, choose the first upper saddle $s=a+ib$ with positive real part,
where $s+\log s=\log x+2\pi i$. Put $u=a/b$,
$b=2\pi-\arctan(1/u)$, $a=ub$ and $r=b\sqrt{1+u^2}$. The strictly
increasing function $a+\log r$ on $u>0$ tends to infinity. Inverting at
$\log x$ gives $s e^s=x$, $b\to2\pi$ and $r\sim\log x$. Define
$$
J=x/s-x\log s,\quad
T(x)=\frac{e^J}{\sqrt{2\pi x(1+s)}},\quad
\Phi(x)=-\operatorname{Im}J+\tfrac12\arg(1+s).
$$
Principal logarithms and square roots give $T=|T|e^{-i\Phi}$. Differentiation
gives $s'=s/[x(1+s)]$, $J'=-\log s$ and
$$
\Phi'(x)=\arg s+\tfrac12\operatorname{Im}\frac{s}{x(1+s)^2}
\sim\frac{2\pi}{\log x}.
$$
The phase has $\Phi(x)\sim2\pi x/\log x$.
[Saddle geometry](../../KnuthGould/SaddleGeometry.lean) ·
[Phase derivative](../../KnuthGould/PhaseDerivative.lean)

Define the upper semicircle coefficient
$$
U(x)=\frac{-i\,r^{-x}}{4\pi^2}\int_0^\pi F(re^{it})e^{-ixt}\,dt.
$$
Cauchy's formula and the reality of the coefficients give the exact identity
$\rho_n=-4\pi n!\operatorname{Im}U(n)$. For the saddle estimate choose angular
half-width $L=r/\sqrt{x}$ around $\theta=\arg s$. The exponent
$e^{re^{it}}-ixt$ has zero first derivative there and second derivative
$-x(1+s)$. Integrating the cubic Taylor error against the central Gaussian
costs at most $160e\sqrt{r/x}$ relative to the Gaussian. The two Gaussian
tails cost at most $\sqrt{8\pi}e^{-r^3/8}$. On the discarded arcs carrying a
translation term the real exponent loses at least $r^2$. The principal strip
has the polynomial bound above. The total contribution of the discarded terms
after normalization is at most $(2\pi+2)(1+r+\pi)\sqrt{xr}\,e^{-r^2}$.
The sum of these bounds is $o(1/\log x)$. It follows that
$$
\frac{\rho_n}{4\pi n!|T(n)|}=\sin\Phi(n)+o(1/\log n).
$$
[Full contour estimate](../../KnuthGould/UpperEstimate.lean) ·
[Detailed Gaussian bound](../../research/phase-spacing.md#2-an-integer-estimate-fine-enough-to-separate-consecutive-samples)

Whenever this comparison fails to determine the strict sign at $n$, the distance
from $\Phi(n)$ to $\pi\mathbb Z$ is $o(1/\log n)$. The derivative estimate
places the corresponding root $t_j$ of $\Phi(t_j)=j\pi$ within $o(1)$ of
$n$. Eventually there is at most one undecided sample within a fixed quarter-unit
neighborhood of a root. The root gaps tend to infinity because $\Phi'\to0$, and
the definite signs on either side of each root are opposite. Inserting one uncertain
sample of either sign, or deleting it when it is zero, still gives one change. Every
late change arises this way and its mark lies in
$(\lfloor t_j\rfloor-1,\lfloor t_j\rfloor+2]$. The mean value theorem gives
$t_{j+1}-t_j\sim\frac12\log t_j$. The bounded displacement of the marks gives
the same gap law for them. Counting crossings yields the bounded phase error and
hence the count asymptotic. [Transfer to sampled signs](../../KnuthGould/RunTransfer.lean)

## Sharp size of signed peaks

**Peak theorem.** For $\sigma\in\{-1,1\}$, with $B_n=B_{n,0}$ for $n\ge2$
and $B_0=B_1=1$,
$$
\limsup_{\substack{n\to\infty\\\sigma\rho_n>0}}
 \frac{(\log n)^2}{n}\log\frac{\sigma\rho_n}{B_n}=-2\pi^2 .
$$
For fixed $\varepsilon>0$ and $b<-2\pi^2$, each sufficiently late interval
$[N,(1+\varepsilon)N]$ contains an index of each sign whose normalized logarithm exceeds
$b$. [Peak rate](../../KnuthGould/ScalarPeak.lean) ·
[Multiplicative windows](../../KnuthGould/PeakLower.lean)

Write $a_n=(\sigma\rho_n)_+/n!$, $H_\sigma(r)=\sum a_n r^n$, and
$G(r)=\exp(e^r-1)$, the Bell generating function. On $|z|=r$ the triangle
inequality gives $2H_\sigma(r)\ge |F(z)|+\sigma F(r)$. Evaluate at
$z=\sqrt{r^2-4\pi^2}+2\pi i$. The period identity gives imaginary part
$2\pi\exp(\exp(\sqrt{r^2-4\pi^2}))$, and the real $F(r)$ is bounded.
This gives the lower logarithmic penalty.

For the upper bound fix $d=2\pi-\eta$ with $0<\eta<\pi/2$.
When $|\operatorname{Im}z|\ge d$, circle geometry gives
$\operatorname{Re}(e^z)\le\exp(r-d^2/(2r))$. When
$\pi\le|\operatorname{Im}z|\le d$, use $e^r\cos\eta$.
The period identity and principal strip bound give
$$
\log\max_{|z|=r}|F(z)|\le\exp(r-d^2/(2r))+O(\log r).
$$
Cauchy's coefficient estimate on radius $r+r^{-2}$ bounds $H_\sigma(r)$
by the maximum on that radius times a geometric factor. Letting $\eta\downarrow0$
gives $\log(H_\sigma(r)/G(r))=(-2\pi^2+o(1))e^r/r$.
[Signed masses](../../KnuthGould/MassRate.lean)

For the coefficient transfer put $P(r)=\max_n a_n r^n$ and $v=r-r^{-2}$.
The geometric comparison $(1-v/r)H_\sigma(v)\le P(r)\le H_\sigma(r)$ gives the
same logarithmic rate for $P$. At a maximizing index $j(r)$ we have
$P(r)\exp(hj(r)/r)\le H_\sigma(r\exp(h/r))$. Taking logarithms and
letting $r\to\infty$, then $h\to0$ on each side, proves $j(r)\sim r e^r$.
Since $B_jr^j/j!\le G(r)$, the maximizing index gives the lower bound in the
peak theorem. Choosing $r e^r=(1+\varepsilon/2)N$ places the index in the
prescribed window. For the upper bound at $n$, choose $r e^r=n$.
Dobiński's formula, keeping its term at $\lfloor e^r\rfloor$, gives
$\log(B_n r^n/n!)\ge e^r-1-3r-\log n-3$ for $r\ge1$.
Combining this with $a_n r^n\le H_\sigma(r)$ proves the upper half of the
limsup. [Coefficient localization](../../KnuthGould/CoefficientPeak.lean) ·
[Bell point mass](../../KnuthGould/PointMass.lean) ·
[Detailed amplitude proof](../../research/scalar-amplitude.md)

## Finite certificates and further sign estimates

The row replays take rational bounds for $\delta$ from a computed ratio hull
and propagate integer numerators for the residual endpoints. Interval arithmetic
certifies agreement of the first corrected saddle prediction with the printed first
column through row $100{,}000{,}000$. Whether this prediction fails infinitely
often on the integer grid remains open.
[Row replays](../../research/experiments/README.md) ·
[First-correction replay](../../research/experiments/contiguous-first-correction.md)

The companion notes give higher-order contour estimates, bounds on near-integer
crossings and a 2-adic proof of sparsity for exact zeros. The Lean library verifies
the Gaussian coefficient algebra, modular determinant evaluations and the sign
implications of phase ordering.
[Higher-order phases](../../research/phase-brackets.md) ·
[Exact zeros](../../research/two-adic-zeros.md) ·
[Verification scope](../verification.md)

## References

- Walaa Asakly, Aubrey Blecher, Charlotte Brennan, Arnold Knopfmacher, Toufik
  Mansour and Stephan Wagner. *Set partition asymptotics and a conjecture of
  Gould and Quaintance*. Journal of Mathematical Analysis and Applications 416
  (2014), 672–682. [Article](https://math.sun.ac.za/swagner/gould.pdf)
- Donald E. Knuth. *The Art of Computer Programming*, volume 4, fascicle 5, §7.2.2.1,
  exercises 188–190. 2019. [Pre-fascicle](https://www.ioccc.org/2019/ciura/fasc5c.pdf#page=89)
- Toufik Mansour. *Interview with Don Knuth*. Enumerative Combinatorics and
  Applications 1 (2021), S3I9. [DOI](https://doi.org/10.54550/ECA2021V1S1I9)
- Michael R. Powers. *Unbounded Oscillation of Euler-Gompertz Diophantine Errors
  from Bell and Gould Numbers*. 2026. [arXiv](https://arxiv.org/abs/2606.20721)
