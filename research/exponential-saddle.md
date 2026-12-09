# An exponentially accurate finite Lambert W sign test

Let $u=\log n\ge1000$, $s=W_1(n)=a+ib$, $r=|s|$, and $h=\sqrt{r/n}$. Let $Z$ be the upper contour coefficient and $T=|T|e^{-i\Phi}$ its leading Gaussian approximation. Write $S_p(n)$ for the finite sum of Gaussian corrections of orders zero through $p$. Choose
$$
 V=\frac{\sqrt n}{1024r},\qquad H=V^2,\qquad p=\lfloor H/100\rfloor.
$$
Then
$$
 \left|\frac{Z(n)}{T(n)}-S_p(n)\right|\le e^{-H/100}.
$$
At integer $n$ this certifies the sign of the scalar Gould residual whenever $|Y_p(n)|>e^{-H/100}$, where $Y_p(n)=-\operatorname{Im}(e^{-i\Phi(n)}S_p(n))$. All quantities in this test come from the model at the given index. The number of terms grows on the scale $n/(\log n)^2$.

## Taylor bound on the central arc

In the angular variable $v=\sqrt{nr}(\theta-\arg s)$, let $D=1+s$ and
$$
 G(\lambda,v)=\frac{r}{s\lambda^2}
       \left[\exp\left(s(e^{i\lambda v/r}-1)\right)-1-\frac{is\lambda v}{r}\right],
 \qquad G(0,v)=-Dv^2/(2r).
$$
At $\lambda=h$ this gives the actual saddle exponent relative to the stationary value. The function $B(w)=\exp(s(e^{iw/r}-1))$ has modulus less than 16 on $|w|\le1$, by $r\ge1$ and $r|e^{iw/r}-1|\le |w|e^{|w|/r}$. Cauchy's estimate bounds the Taylor remainder of $B$ after its quadratic term by $32|w|^3$ for $|w|\le1/2$. Hence
$$
 |G(\lambda,v)-G(0,v)|\le32|\lambda||v|^3\qquad(|\lambda v|\le1/2).
$$

Set $A_m(v)=[\lambda^m]\exp(G(\lambda,v)-G(0,v))$. On $|\lambda|=1/(256\max(1,|v|))$ the last bound is at most $v^2/8$, so
$$
 |A_m(v)|\le e^{v^2/8}(256\max(1,|v|))^m.
$$
The precise Gaussian in the central integral has absolute value $e^{-\beta v^2}$ with $\beta=(1+a)/(2r)\ge1/4$. Dividing by its full-line integral multiplies absolute error bounds by at most one since $|\sqrt{2\pi r/D}|\ge1$. Put $\nu=256hV=1/(4\sqrt r)\le1/4$. On $|v|\le V$, expand through weight $2p+1$. The omitted tail, multiplied by the Gaussian and integrated, has absolute error at most
$$
 \frac{\sqrt{8\pi}}{1-\nu}\,\nu^{2p+2}\le 8\cdot4^{-H/50}.
$$
Here $V>1$, and $p+1>H/100$.

For $|v|\ge V$ and $m\le2p+1$, use $(|v|/V)^m\le\exp(m(v^2-H)/(2H))$. Extending the polynomial terms of the weighted sum to the full line therefore adds an error at most
$$
 \frac{e^{-H/8}}{V(1-\nu)(1/8-(2p+1)/(2H))}
 \le\frac{16}{V}e^{-H/8}.
$$
For this bound one uses $\int_V^\infty e^{-c(v^2-V^2)}dv\le1/(2cV)$ and $H\ge10^6u$, which follows from $r\le2u$ and $u\ge1000$. Each odd weight is an odd polynomial in $v$ and has zero full-line Gaussian moment. The resulting normalized finite sum is exactly $S_p$. [Finite moment construction](sparse-crossings.md).

## Contour outside the central arc

The angular half-width is $L=V/\sqrt{nr}$. The variation of the height $\operatorname{Im}(re^{i\theta})$ on the central arc is at most $rL=hV<1$. Since the stationary height $b=2\pi-\arg s$ lies between $5\pi/3$ and $2\pi$, the whole window is on the first upper sheet and lies inside the upper semicircle. The principal-strip remainder there has absolute bound $1+r+\pi$.

The centered arc estimate has a gap equal to the minimum of $r^2e^{r-1}L^2/(2\pi)$, $e^r/8$ and $e^{r-1}\pi^2/(4r)$. The first is at least $H/(2\pi e)>H/20$, since $n=r e^a$ and $a\le r$. The other two exceed $H/20$ using $H=n/(2^{20}r^2)$ and $r\ge 1$. The exponent at the saddle is $G_*=na/r^2\ge n/(4u)\ge1+H/20$ since $a\ge r/2$ and $0.99u\le r\le 2u$. Combining the off-window bound with the principal-strip remainder on the window gives a normalized error at most
$$
 4\pi(1+r+\pi)\sqrt{nr}\, e^{-H/20}\le e^{-H/25}.
$$
In detail, the model contribution on the central arc has prefactor of modulus $2\pi e^{G_*}$, and changing angular variables introduces $1/\sqrt{nr}$. Outside the central arc the original amplitude is bounded by $1+r+\pi+(r+\pi)e^{G_*-H/20}$. Multiplying by the angular length at most $\pi$, adding the central strip remainder and dividing by the prefactor and the Gaussian scale gives the stated conservative bound. Its prefactor has logarithm less than $u$ while $H/100\ge u$. [Effective contour estimates](effective-phase.md) · [Formal off-window bound](../KnuthGould/ArcLoss.lean).

The three errors sum to at most $e^{-H/100}$ using $H\ge10^6u$ and $V\ge1$. At integer indices $\rho_n/(4\pi n!|T|)=-\operatorname{Im}(e^{-i\Phi}Z/T)$. Taking an imaginary part thus incurs at most the same absolute error.

## A terminating version with integer inputs

For integer $n$ in this range put $d=\operatorname{bitlength}(n)$, the number of binary digits of $n$, and instead set
$$
 V=\frac{\sqrt n}{2048d},\qquad H=\frac{n}{2^{22}d^2}.
$$
Now $H$ is rational, so $p=\lfloor H/100\rfloor$ can be found by integer division. Since $u\le d\le2u$ and $r\le2u$, this $V$ is no larger than the preceding choice and still satisfies $H\ge10^6u$. Every estimate above holds with these values, including $\nu=256hV\le1/4$ and the gap lower bounds relative to the new $H$.

Put $q=2^{-\lfloor H/200\rfloor}$. Approximate $Y_p(n)$ by a rational $y$ with $|y-Y_p(n)|\le q/4$. This takes finitely many elementary interval computations: bracket the unique saddle angle by refining rational intervals, evaluate the finite Gaussian moments on these intervals, and refine until the output width is below $q/2$. For bracketing without equality tests one can enumerate all rational pairs whose endpoint signs in the saddle equation are strict; strict bracketing pairs of arbitrarily small width exist by strict monotonicity. The algebraic denominators $s$ and $1+s$ are nonzero. All elementary functions in this construction are computable to any specified absolute accuracy. Return the sign of $y$ if $|y|>q/2$, otherwise flag. Since $e^{-H/100}<q/4$, each returned sign is certified. A flag implies
$$
 \left|\frac{\rho_n}{4\pi n!|T(n)|}\right|\le q\le2\exp(-H\log(2)/200).
$$
This holds without any hypothesis on arithmetic coincidences. The [small-sine counting theorem](sparse-crossings.md) therefore bounds the number of flags through $N$ by $O_\varepsilon(N^\varepsilon)$ for each $\varepsilon>0$, because $|Z/T|\to1$ and $H\asymp n/(\log n)^2$. The test controls a growing-order model; eventual exactness of the first-order predictor still depends on the integer crossings in the [phase brackets](phase-brackets.md).
