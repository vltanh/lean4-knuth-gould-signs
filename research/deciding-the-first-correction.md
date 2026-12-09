# Classifying the first prediction in polynomial time with sparse undecided rows

Consider the three possible results **agrees**, **disagrees**, and **undecided** for the first corrected Lambert $W$ sign at a given integer $n$. There is a deterministic algorithm that returns a correct verdict whenever it declares agreement or disagreement. Its running time is polynomial in the binary input length. For every $\varepsilon>0$, the number of undecided rows through $N$ is $O_\varepsilon(N^\varepsilon)$. The bound concerns the number of undecided comparisons. A row classified as a disagreement is an actual failure of the first correction.

Here the sign of a zero is zero. The algorithm may leave ties undecided. Its guarantee is unconditional and covers the actual integer grid. It does not imply that only finitely many rows have the verdict **disagrees**.

## Decision

Let $d$ be the bit length of $n$. Below $2^{1500}$ one may return undecided or run an independent finite certificate. This alters the counting bound by a fixed constant. Above that cutoff put
$$
 p=\max\{2,\lfloor\sqrt{\lfloor(d-1)/2000\rfloor}\rfloor-1\},
 \qquad q=n^{-p}.
$$
Since $\log n\ge(d-1)\log 2$, order two is covered by the explicit $\log n\ge1000$ theorem. For $p>2$ we have $1000(p+1)^2\le(d-1)/2$. In both cases the [effective contour estimate](effective-phase.md) gives
$$
 |Y_p(n)-R(n)|\le n^{-p-1/2}<q/4,
 \qquad R(n)=\frac{\rho_n}{4\pi n!|T(n)|}.
$$
Compute rational approximations $y_1,y_p$ to the two model scores with errors at most $q/4$. If both absolute values exceed $q/2$, compare their signs. Otherwise return undecided. These rational comparisons terminate even when a score vanishes. At a strict verdict the first estimated sign equals the first model sign and the second equals the sign of the actual residual. At an undecided index, either $|Y_1|\le3q/4$ or $|R|\le q$. One may also stop earlier whenever certified intervals already give both strict signs. [Interval implementation](experiments/certify_phase_comparison.py).

## Why few comparisons are undecided

As $p\to\infty$, $q$ is smaller than every fixed inverse power of $n$. The [small-sine theorem](sparse-crossings.md) therefore gives $O_\varepsilon(N^\varepsilon)$ rows with $|R|\le q$, since $|Z/T|\to1$.

The same count holds for $|Y_1|\le 3q/4$. Indeed $Y_1=|S_1|\sin\Phi_1$, $|S_1|\to1$, and $\Phi_1'(x)\sim2\pi/\log x$. Each such row is within $O_A(j^{-A})$ of the explicit first corrected crossing $F_1(j)$ for every fixed $A$. In the integer determinant proof in the small-sine paper, the normalized model curves from **any fixed order**, including order one, converge in every fixed derivative to $z\log z/2$ after the affine normalization. Fix determinant degree $k$ and the number $m=(k+1)(k+2)/2$ of monomial columns. Near these points the ordinate perturbation in normalized coordinates is $O(J^{-m-2})$ on $J\le j\le2J$, by taking $A=m+1$. The divided differences are unchanged up to $o(1)$ through order $m-1$. The same nonzero integer determinant thus bounds the count on the block by $O_k(J^{8/[3(k+3)]})$. Choosing $k$ and summing the blocks proves the assertion for the first score. The interval implementation can abstain when $|Y_1|<q$ or $|Y_p|<q$, in which case $|R|<5q/4$ in the latter case. The same counting proof applies to these constant factors. This second estimate handles near-ties of the predictor even when the actual residual is well separated from zero.

## Bit complexity

The mathematical algorithm uses integers, dyadic intervals, and elementary functions. Here is one implementation-independent polynomial bound on the precision and operation count. The saddle parameter $v=a/b$ solves
$$
 f(v)=v b+\log(b\sqrt{1+v^2})-\log n=0,\qquad b=2\pi-\arctan(1/v).
$$
The unique positive root lies in $(0,d)$ for the stated range. On $v>0$, $f'=b+(2v+1/b)/(1+v^2)>1$. Certified bisection therefore needs $O(P+\log d)$ midpoint tests for absolute accuracy $2^{-P}$. Evaluate $f$ with absolute error at most $2^{-P-3}$; if its interval contains zero then the midpoint's distance from the root is at most the interval width. This avoids an exact transcendental equality test. One can start on $[1,d]$ in this range. The implementation first tries a Newton proposal, accepts it only after bounding its distance to the root, and falls back to certified bisection when the proposal fails or leaves too wide an interval.

For completeness, the coefficients $C_k$ of $S_p$ can be computed exactly as Laurent polynomials in $w=1+s$ with rational coefficients. Use the order-by-order exponential recurrence in the [phase bracket proof](phase-brackets.md), collecting equal powers of its auxiliary angular variable and of $w$ at each step. Orders up to $m=2p$ require only polynomially many coefficient slots and convolutions. The angular degree is at most $3m$, and the powers of $w$ after Gaussian integration lie between $-3p$ and $p$. Before integration, an exponential term of weight $m$ has a denominator dividing $m!((m+2)!)^m$, by the multinomial expansion of the exponential and the derivative factorials. The Touchard polynomials have nonnegative integer coefficients bounded in sum by $(m+2)^{m+2}$ at each derivative order up to $m+2$. At most $m$ factors occur. The Gaussian moment contributes at most $(3m-1)!!$ for even maximal degree, or the next larger even-order moment when needed. Expanding $s=w-1$ and summing at most exponentially many partitions also costs only polynomially many bits of coefficient height. These bounds apply as well to the intermediate weight polynomials via their truncated exponential expressions.

Here $1<|w|\le3d$. Evaluations of these Laurent polynomials and their first derivatives consequently have magnitude bounded by $2^{\operatorname{poly}(p,\log d)}$. Since $|w|>1$, inverse powers of $w$ introduce no small denominator. The phase is $n(\arg s+b/r^2)+\arg w/2$, so its sensitivity to small errors in $s$ is at most $2^{O(d)}$ on this saddle branch. It therefore suffices to carry
$$
 P=O((p+1)d)+\operatorname{poly}(p,\log d)
$$
bits of working precision to compute both scores to $q/4$. One may double precision until the interval width suffices. Each elementary operation has polynomial bit cost here. For example log can use binary range reduction followed by the geometrically convergent atanh series, square roots use integer scaling, and trigonometric evaluation at a large argument can halve the argument to the unit interval and double back at most $O(d)$ times with $O(d)$ guard bits. The arctangent arguments $1/v$ and $b/(1+a)$ used near the saddle are small. Machin's formula suffices for $\pi$. All these bounds are polynomial in $d$, since $p=O(\sqrt d)$. The theorem refers to unbounded integer arithmetic in the standard bit model. A concrete MPFI installation also has finite memory and arithmetic range.
