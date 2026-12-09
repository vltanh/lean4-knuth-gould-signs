# The first corrected phase at integer crossings

Let $s=W_1(x)=a+ib$, $r=|s|$, and use the upper-contour coefficient $Z$, Gaussian $T$, and increasing unwrapped phase $\Psi=-\arg Z$ of the [saddle manuscript](saddle-draft.md). At sufficiently large natural indices the actual residual has the sign of $\sin\Psi(n)$. Put
$$
C_1(s)=-\frac{2s^4+9s^3+16s^2+6s+2}{24(1+s)^3},\qquad
\Phi_1(x)=\Phi(x)-\arg(1+C_1(s)/x).
$$
The argument here is the branch tending to zero. The first corrected predictor has the sign of $\sin\Phi_1(n)$. These definitions include sign zero when the corresponding sine vanishes.

## The mismatch interval and its length

For each sufficiently large integer $j$, define $\eta_j$ and $x_j$ by
$$
\Phi_1(\eta_j)=j\pi,\qquad \Psi(x_j)=j\pi .
$$
Then
$$
x_j-\eta_j\sim\frac{(\log\eta_j)^2}{144\eta_j^2}
             \sim\frac{1}{36j^2}.
$$
In particular, the true crossing occurs **after** the first corrected crossing. Earlier work on this branch placed it before the uncorrected Gaussian crossing.

At all sufficiently large indices a discrepancy occurs precisely when
$$
\eta_j\le n\le x_j
$$
for some $j$. A strictly interior integer gives opposite nonzero signs. An integer at either endpoint gives exactly one zero and one nonzero sign. The unique candidate for each crossing is $m_j=\lceil\eta_j\rceil$. With $d_j=m_j-\eta_j$, the exact condition is $d_j\le x_j-\eta_j$. Thus for every $0<\varepsilon<1/36$ and all sufficiently large $j$,

- $j^2 d_j\le 1/36-\varepsilon$ implies a discrepancy at $m_j$.
- $j^2 d_j\ge 1/36+\varepsilon$ rules out a discrepancy at that crossing.

In particular $\liminf j^2d_j<1/36$ implies infinitely many discrepancies, and $\liminf j^2d_j>1/36$ implies eventual correctness. At the boundary, the window admits the further expansion
$$
j^2(x_j-\eta_j)=\frac1{36}-\frac1{8\log j}
                         +O\bigl((\log j)^{-2}\bigr).
$$
In particular, $j^2 d_j\ge 1/36$ rules out a discrepancy for all sufficiently large $j$. When $\liminf j^2d_j=1/36$, a liminf of $(\log j)(j^2d_j-1/36)$ strictly below $-1/8$ again implies infinitely many discrepancies, and one strictly above $-1/8$ implies eventual correctness. These tests use the ceiling, since an integer on the other side of $\eta_j$ is outside the interval.

There is also an eventual sign certificate using only the two explicit phases. If $\sin\Phi(n)$ and $\sin\Phi_1(n)$ have the same strict sign, then the residual has that sign. Indeed, let $\xi_j$ be the uncorrected crossing $\Phi(\xi_j)=j\pi$. Section 4 of the saddle manuscript proves $x_j<\xi_j$ eventually, so the crossings are ordered $\eta_j<x_j<\xi_j$. Consecutive triples are disjoint, since shifts tend to zero and the crossing spacing tends to infinity. Outside the closed intervals $[\eta_j,\xi_j]$ all three signs coincide. Inside the open interval $(\eta_j,\xi_j)$ the two explicit predictions have opposite signs. At $n=\eta_j$ the residual has the strict sign of the uncorrected phase, and at $n=\xi_j$ it has the strict sign of the corrected phase. At $n=x_j$ the residual vanishes and the predictions have opposite signs.

## The next complex saddle coefficient

With $D=1+s$, put $P_1=1$ and $P_{k+1}=(1+s)P_k+sP_k'$. These are the Touchard polynomials of order $k$ divided by $s$. At the stationary angle $\theta_0=\arg s$, the exponent $H(\theta)=\exp(re^{i\theta})-ix\theta$ satisfies
$$
H^{(k)}(\theta_0)=i^k xP_k(s),\qquad k\ge2,
$$
since $s e^s=x$. The second coefficient is
$$
C_2(s)=-\frac{P_6}{48D^3}+\frac{7P_3P_5}{48D^4}
  +\frac{35P_4^2}{384D^4}-\frac{35P_3^2P_4}{64D^5}
  +\frac{385P_3^4}{1152D^6}.
$$
Expansion gives
$$
C_2(s)=\frac{4s^8-12s^7-143s^6-384s^5-588s^4-636s^3+100s^2+24s+4}
                   {1152(1+s)^6}
       =\frac{s^2}{288}-\frac{s}{32}+\frac{13}{1152}+O(r^{-1}).
$$
In particular $\operatorname{Im}C_2(s)=ab/144-b/32+O(r^{-1})$.

For the error estimate set $v=\sqrt{xr}(\theta-\theta_0)$ and $h=\sqrt{r/x}$. Use the logarithmic window $|v|\le\log x$. Section 3 of the saddle manuscript bounds the discarded contour and the omitted Gaussian tails on the relative Gaussian scale by $O(x^{-M})$ for every fixed $M$. On this window $|H^{(k)}|=O_k(xr^{k-1})$ for each fixed $k$. Indeed the orbit differs from $s$ by $O(r\log x/\sqrt{xr})=o(1)$, so the inner exponential has modulus $O(x/r)$ and its $k$-th angular derivative is that exponential times a polynomial of degree $k$ in the orbit. Taylor's theorem through degree seven gives
$$
H(\theta)-H(\theta_0)
=-\frac{D}{2r}v^2+\sum_{p=1}^{5}h^p c_p(x)v^{p+2}
  +O(h^6|v|^8),\qquad c_p(x)=O(1).
$$
The perturbation of the quadratic is uniformly $o(1)$ on this window, since $h(\log x)^3\to0$. Expand its exponential through ordinary degree five, and within the resulting finite polynomial collect the terms of total weight at most five, giving weight $p$ to $h^pc_pv^{p+2}$. The remainder is $O(h^6(1+|v|^{42}))$. To check this bound, the error in the exponent contributes $O(h^6|v|^8)$. The ordinary degree-six remainder is bounded by a constant times $h^6(1+|v|^7)^6$ since the perturbation is uniformly small. The finite discarded monomials have weight at least six and degree at most $35$ in $v$. As $\operatorname{Re}(D/r)\to1$, multiplying by the Gaussian makes the bound integrable uniformly in $x$. The full-line Gaussian integral $\sqrt{2\pi r/D}$ has modulus bounded away from zero. Accordingly the relative error after integration is $O(h^6)$.

A term of total weight $w$ has the same parity in $v$ as $w$. Weights one, three and five therefore integrate to zero on the symmetric window. Weight two yields $C_1/x$. Weight four comes from the derivative combinations $H^{(6)}$, $H^{(3)}H^{(5)}$, $(H^{(4)})^2$, $(H^{(3)})^2H^{(4)}$ and $(H^{(3)})^4$. Using normalized Gaussian moments $(2k-1)!!/[xD]^k$ in the original angular coordinate gives exactly $C_2/x^2$. This proves the uniform real-index expansion
$$
\frac{Z(x)}{T(x)}=1+\frac{C_1(s)}x+\frac{C_2(s)}{x^2}+O(r^3/x^3).
$$

## Passage to the integer grid

Since $C_1=O(r)$ and $C_2=O(r^2)$, taking the imaginary part of the logarithm of $Z/[T(1+C_1/x)]$ gives
$$
\Psi(x)-\Phi_1(x)
=-\frac{\operatorname{Im}C_2(s)}{x^2}+O(r^3/x^3)
\sim-\frac{ab}{144x^2}.
$$
Here $a\sim r\sim\log x$ and $b\to 2\pi$. The two phases have derivatives asymptotic to $2\pi/\log x$. For $\Psi$ this is the differentiated estimate in the saddle manuscript. For $\Phi_1$ it follows by differentiating the explicit correction using $s'=s/[x(1+s)]$, $C_1'=O(1)$, and $C_1=O(r)$.

At $x=\eta_j$ the true phase is strictly below $j\pi$. Its deficit tends to zero faster than $1/\log\eta_j$. On $[\eta_j,\eta_j+1]$ the derivative of the true phase is uniformly asymptotic to $2\pi/\log\eta_j$, so there is exactly one crossing there. The mean value theorem gives
$$
x_j-\eta_j\sim\frac{ab}{144\eta_j^2}\frac{\log\eta_j}{2\pi}
             \sim\frac{(\log\eta_j)^2}{144\eta_j^2}.
$$
Both phases are asymptotic to $2\pi x/\log x$, hence $\eta_j\sim j\log j/2$. This yields the stated constant $1/36$. Successive crossing pairs are separated by gaps tending to infinity, since both phase derivatives tend to zero. Between the pairs both phases lie in the same open interval between consecutive multiples of $\pi$. Within each pair they lie on opposite sides of $j\pi$, with endpoints handled by the sign-zero convention. This proves the integer criterion.

For the refinement at the boundary, abbreviate $x=\eta_j$, $A=a(x)$, $b=b(x)$, $r=r(x)$ and $\theta=\arg s(x)$. The explicit phase gives $j=x(\theta+b/r^2)/\pi+O(1)$. On $[x,x+1]$ the differentiated estimate above and $\theta'=-b/(x|1+s|^2)$ give $\Psi'=\theta+O(1/x)$. Substituting in the mean value formula yields
$$
j^2(x_j-\eta_j)=\frac{\operatorname{Im}C_2(s)}{\pi^2}
                      \frac{(\theta+b/r^2)^2}{\theta}
                      +O(A^4/x).
$$
Here $\theta=\arctan(b/A)=b/A+O(A^{-3})$, and $b=2\pi-\theta=2\pi(1-1/A+O(A^{-2}))$. Consequently
$$
\frac{(\theta+b/r^2)^2}{\theta}
      =\frac bA\left(1+\frac2A+O(A^{-2})\right),\qquad
\operatorname{Im}C_2(s)=\frac{Ab}{144}\left(1-\frac{9}{2A}+O(A^{-2})\right).
$$
Combining these equations gives $1/36-1/(8A)+O(A^{-2})$. Finally $x=r e^A$, so $j/e^A=r(\theta+b/r^2)/\pi+O(e^{-A})=2+O(1/A)$. Therefore $A=\log(j/2)+O(1/\log j)$, proving the refinement in terms of $j$.

## A fixed-grid bound for the number of discrepancies

For the first corrected prediction the number of disagreements through $N$ is
$$
 O\bigl((N/\log N)^{8/15}\bigr).
$$
The proof works on the original integer grid. It counts **every** late integer in the larger band $|n-F(j)|\le C/J^2$ on $J\le j\le 2J$, where $F=F_1$ is the inverse of the corrected phase divided by $\pi$. The width result above places every disagreement in this band.

Use the normalized coordinates from the [determinant argument](sparse-crossings.md#an-integer-determinant), with $p=1$ throughout. Its analytic inverse calculation applies to every fixed order. In particular, the sheared ordinate of the limiting curve is $y=z\log z/2$ on $1\le z=j/J\le 2$, with convergence in every fixed derivative. It also gives $F''(t)\sim1/(2t)$: differentiate the normalized curves twice at $z=1$. Here the sampled ordinate differs from the scaled model by $O(J^{-3})$. For points whose indices are separated by at least $H$, a divided difference of order $k$ in any of the monomial columns changes by $O_k(J^{-3}(J/H)^k)$. The implied constants are uniform on this compact interval.

Take the following successive sets of monomials. In the table $m$ is the number of columns, $S$ is their total degree sum, and $B=m(m-1)/2$.

| Columns | $m$ | $S$ | $B$ | Minimum separation $H$ | Short interval length |
| --- | ---: | ---: | ---: | --- | --- |
| $1,z,y$ | 3 | 2 | 3 | $1$ | $c_1J^{1/3}$ |
| $1,z,y,z^2,zy$ | 5 | 6 | 10 | $J^{1/3}$ | $c_2J^{2/5}$ |
| $1,z,y,z^2,zy,y^2$ | 6 | 8 | 15 | $KJ^{2/5}$ | $c_3J^{7/15}$ |

Each set is preserved by the ordinate shear $y\mapsto y-az$ with determinant one. Each limiting family has the zero-count property in the determinant proof: in degree $k$ its log powers start at zero and are consecutive. Therefore the exact normalized model determinant divided by the Vandermonde is bounded above and away from zero, including coalescing nodes. For separated near-integer data, the divided-difference perturbation at the highest order $k=m-1$ is respectively $O(J^{-1})$, $O(J^{-1/3})$, and $O(K^{-5})$. Fix $K$ large enough to preserve the lower bound in the third case. A determinant for $m$ separated data points in an interval of length $c_i J^{1-S/B}$ would now be nonzero, while its integer multiple $J^S\Delta$ would have modulus at most a constant times $c_i^B<1$. Hence such an interval contains at most $m-1$ points from any $H$-separated subset.

In the first line this already bounds the total number of candidates per short interval. For each later line, greedily choose the first remaining candidate and discard all candidates within $H$ to its right, repeating until none remain. Each discarded group contains $O(1)$ points by the preceding line: its length is only a fixed multiple of that line's short interval length. Thus each short interval on the third line contains $O(1)$ candidates, with no separation assumption on the original set. Covering $[J,2J]$ takes $O(J^{8/15})$ such intervals. Dyadic summation up to $j\ll N/\log N$ proves the stated bound.

## Translated sampling grids

For a hypothetical sampling grid $\mathbb Z+\alpha$, use the continuous contour signal $\sin\Psi(x)$. The shifts yielding a discrepancy at crossing $j$ form the projection of $[\eta_j,x_j]$ to the unit circle. Its length is $w_j=x_j-\eta_j$. For the normalized uniform measure $d\alpha$, let $E_J(\alpha)$ count discrepancies at crossings $j\ge J$. Integration of the nonnegative sum gives
$$
\int_0^1 E_J(\alpha)\,d\alpha
=\sum_{j\ge J}w_j
=\frac{1}{36J}-\frac{1}{8J\log J}
         +O\!\left(\frac1{J(\log J)^2}\right).
$$
Here $\sum_{j\ge J}j^{-2}=J^{-1}+O(J^{-2})$, and comparison with the integral, followed by integration by parts, gives $\sum_{j\ge J}j^{-2}/\log j=(J\log J)^{-1}+O(1/(J(\log J)^2))$. This expectation also bounds the probability of at least one discrepancy from crossing $J$ onward. The first Borel–Cantelli lemma shows that almost every shift has only finitely many discrepancies. For every $s>1/2$ the sum $\sum_j w_j^s$ converges, so the Hausdorff dimension of the shifts with infinitely many discrepancies is at most $1/2$.

The shifts with infinitely many *strict* mispredictions form a dense $G_\delta$. To see density, fix a nonzero integer $h$. Since $F''(t)\sim 1/(2t)$, the van der Corput second-derivative test on $[J,2J]$ gives
$$
\left|\sum_{J\le j<2J}\exp(2\pi i hF(j))\right|
            \ll \sqrt{J|h|}+\sqrt{J/|h|}.
$$
The same bound holds for subintervals of the block. Dyadic summation and Weyl's criterion therefore show that $F(j)\bmod 1$ is equidistributed. Every tail of those fractional parts is dense. Since $w_j>0$, the union over $j\ge J$ of the projections of $(\eta_j,x_j)$ is open and dense for every $J$. Intersecting these open dense sets gives the claimed dense $G_\delta$ by the Baire category theorem. Knuth's original grid is the particular shift $\alpha=0$. These translated-grid conclusions leave its individual status undecided.
