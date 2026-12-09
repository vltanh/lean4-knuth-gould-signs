# A uniform first-correction certificate starting at row 20,000

For every integer $n\ge20000$, put $u=\log n$, $s=W_1(n)=a+ib$, $r=|s|$, $D=1+s$ and $h=\sqrt{r/n}$. With the [normalized residual and model scores](effective-phase.md), one has
$$
 |R(n)-Y_1(n)|\le (r/n)^2+90000(r/n)^3+8n^{-3.6}<2^{-15}.
$$
The same bound applies to $|Z/T-S_1|$. Thus whenever the first corrected score has magnitude above the right side, it gives the true sign. A direct contour computation can decide rows with smaller scores. Every bound in this statement has the explicit starting row indicated.

## The central window

We use $V=4\sqrt u$ in the scaled angle $v=\sqrt{nr}(\theta-\arg s)$. The identity $n=r e^a$ gives $a>0$, $3\pi/2<b<2\pi$, $a=u-\log r$ and
$$
 8<r\le\sqrt{u^2+4\pi^2}<1.2u,\qquad
 a/r>0.76,\qquad hV<0.31 .
$$
Indeed $r\le8$ would imply $a\ge\log(2500)$ and $r^2\ge a^2+(3\pi/2)^2>64$. Also $a\ge u-\log(1.2u)\ge\log(20000)-\log(1.2\log(20000))$. The function $a/\sqrt{a^2+4\pi^2}$ at this lower bound exceeds $0.76$. Finally $hV\le\sqrt{19.2}\,u e^{-u/2}$, decreasing for $u\ge\log(20000)$. The height variation $r|\theta-\arg s|$ in the window is at most $hV$. This keeps the arc inside the first sheet and the right quadrant.

Use $G(\lambda,v)$ and $A_m(v)$ from the [Gaussian expansion](effective-phase.md#central-gaussian-estimate). A sharper Taylor estimate is available here. The power series of $B(w)=\exp(s(e^{iw/r}-1))$ is majorized coefficient by coefficient in absolute value by that of $g_r(w)=\exp(r(e^{w/r}-1))$, and the latter coefficients decrease with $r$. For $|w|\le1/2$, the Taylor remainder of $B$ beyond degree two is bounded by $K|w|^3$ with
$$
 K=8\big[\exp(8(e^{1/16}-1))-1-1/2-9/64\big]<0.28.
$$
This is the third-degree tail of $g_8$ evaluated at $1/2$ and divided by $(1/2)^3$. The numerical inequality can be checked with rational bounds, using $\sum_{j=0}^8 x^j/j!+x^9/(9!(1-x/10))$ as an upper bound for each exponential at $0\le x\le1$.

Consequently $|G(\lambda,v)-G(0,v)|\le0.28|\lambda|\,|v|^3$ when $|\lambda v|\le1/2$. Cauchy's coefficient estimate at $|\lambda|=1/(2\max(1,|v|))$ implies
$$
 |A_m(v)|\le e^{0.14v^2}(2\max(1,|v|))^m .
$$
The Gaussian has modulus $e^{-\beta v^2}$ for $\beta=(1+a)/(2r)>0.38$, and its full-line integral has modulus $|\sqrt{2\pi r/D}|>1$. On $[-V,V]$, retain weights zero through five. The normalized remainder is bounded by
$$
 \frac{64 h^6}{1-2hV}\int_{\mathbb R} \max(1,|v|)^6 e^{-0.24v^2}\,dv
 \le \frac{64 h^6}{0.38}\left(2+\frac{15\sqrt\pi}{8(0.24)^{7/2}}\right)<90000 h^6 .
$$

For $|v|\ge V$ and $m\le5$, use $(|v|/V)^m\le\exp(5(v^2-V^2)/(2V^2))$. The omitted Gaussian tails of the retained polynomial have normalized magnitude at most
$$
 \frac{e^{-0.24V^2}}{V(1-2hV)(0.24-5/(2V^2))}<2 n^{-3.84}.
$$
Here $V>12$ and $0.24-5/(2V^2)>0.22$. The full-line integrated sum is $S_2$ since its odd weights have zero Gaussian integral.

## The rest of the circle

Write $G_*=na/r^2$ and $g(t)=\operatorname{Re}\exp(re^{it})$. At both endpoints of the central window the exponent loses at least
$$
 G_*-g(t)\ge (\beta-0.28 hV)V^2>0.29V^2=4.64u
$$
by the same Taylor bound at $\lambda=h$. On the right half of the first sheet the exponent outside the window is bounded by the maximum of these endpoint values and 1. This follows from the sign of $g'(t)=-r e^{r\cos t}\sin(t+r\sin t)$, as in the [direct contour proof](contour-certificate.md#bounding-the-discarded-arc). On the left half, $g\le1$.

If $r\ge3\pi$, sheets of index at least two on the right half have $g\le M_2=\exp(\sqrt{r^2-9\pi^2})$. With $G_*=e^a a/r$, one has
$$
 \log(G_*/M_2)
 \ge \frac{5\pi^2}{2r}-\frac{2\pi^2}{a^2}>\frac{2\pi^2}{r}.
$$
For the first term use $a^2=r^2-b^2$ and $b\le2\pi$; for the second use $\log(r/a)=\tfrac12\log(1+b^2/a^2)\le b^2/(2a^2)$. The strict final inequality follows from $a>0.76r$, $r>8$. Since $1-e^{-z}\ge z/(1+z)$ for $z\ge0$ and $r>8$, this gives $G_*-M_2\ge4G_*/r>3n/r^2>4.64u$. Also $G_*-1>4.64u$. For these last comparisons use $r\le1.2u$, $G_*>0.76n/r$, and $n/u^3\ge20000/(\log(20000))^3>20$.

The sheet remainder has modulus at most $1+r+\pi$. The exact off-window integral bound in the [direct contour proof](contour-certificate.md) now bounds the normalized arc error, including the central sheet remainder, by
$$
 4\pi(1+r+\pi)\sqrt{nr}\,e^{-4.64u}\le6n^{-3.64}.
$$
Indeed $4\pi(1+1.2u+\pi)\sqrt{1.2u}\,e^{-u/2}<6$ at $u=\log(20000)$ and decreases thereafter. The sheet with index zero contributes only the bounded remainder.

Adding the three errors gives $|Z/T-S_2|\le90000(r/n)^3+8n^{-3.6}$. The [second-coefficient table](phase-brackets.md) gives $|C_2(s)|\le(4|D|^2+44|D|+53)/1152+1/(|D|-1)<r^2$, since $r\le|D|\le1+r$ and $r>8$. Now $S_2-S_1=C_2/n^2$ gives the claimed bound for $S_1$. To verify the constant $2^{-15}$, replace $r/n$ by $1.2u e^{-u}$ and substitute $u=\log(20000)$, where this upper bound is largest. The sum is less than $0.000020$. Taking the signed imaginary part of the normalized contour gives the result for $R-Y_1$.

## A one-sided test at every row beyond one hundred million

Let $t_n\in[0,\pi)$ be the remainder of $\Phi_1(n)$ modulo $\pi$, and let $I_n=\operatorname{Im} C_2(W_1(n))$. At every integer $n\ge10^8$,
$$
 \big|n^2(\Phi_1(n)-\Psi(n))-I_n\big|<1/100,\qquad I_n>1/4 .
$$
Here $\Psi=\Phi-\arg(Z/T)$, with the principal small argument, and $\Phi_1=\Phi-\arg S_1$ on the same branch. Thus the true phase lags the first model. These two finite arithmetic tests apply directly to the given row:
$$
 n^2t_n\le I_n-1/100\quad\Longrightarrow\quad\text{the first correction is wrong},
 \qquad
 n^2t_n\ge I_n+1/100\quad\Longrightarrow\quad\text{it is right}.
$$
The narrow gap between these cutoffs concerns the accuracy of the test. A genuine first-correction failure occurs exactly when $0\le t_n\le\Phi_1(n)-\Psi(n)$. In particular the window has its lower endpoint at the modeled zero. We count the sign of zero as zero.

For the proof, retain weights through seven in the central calculation above. Its tail is bounded by
$$
 \frac{256h^8}{0.38}\left(2+\frac{105\sqrt\pi}{16(0.24)^{9/2}}\right)<6\cdot10^6 h^8 .
$$
The polynomial-tail proof works with $7/(2V^2)$ in place of $5/(2V^2)$ and still gives $2n^{-3.84}$ since $V>12$ and $0.24-7/(2V^2)>0.21$. Thus $|Z/T-S_3|\le6\cdot10^6 (r/n)^4+8n^{-3.6}$. Put $R_2=Z/T-S_2$ and use the [third-coefficient table](phase-brackets.md) to bound $|C_3|$ by $64(1+r)^3$. We obtain
$$
 n^2 |R_2|\le \frac{64(1+r)^3}{n}+
 \frac{6\cdot10^6r^4}{n^2}+8n^{-1.6}<0.0081 .
$$
Indeed each upper bound after substituting $r\le1.2u$ decreases for $u\ge\log(10^8)$ and their sum there is less than $0.00804$.

The first-coefficient partial fractions give $|S_1-1|\le(2r+16)/(24n)<3\cdot10^{-8}$. Also $|C_2|<r^2$, so $|C_2|\,|S_1-1|<0.000013$. The same monotonicity check gives both numerical bounds. Set $z=(C_2/n^2+R_2)/S_1$. Then $|n^2 z-C_2|<0.0082$ and $n^2|z|\le r^2+0.0082$. In particular $|z|<1/2$ and $2n^2|z|^2<10^{-9}$. The power series of $\log(1+z)$ gives $|\log(1+z)-z|\le2|z|^2$. Taking imaginary parts gives the phase estimate because $Z/T=S_1(1+z)$ and both multipliers are close to one.

Finally $A=1+a\ge1+u-\log(1.2u)>16$. The second-coefficient Laurent polynomial gives
$$
 I_n\ge b(8A-44)/1152-1/(A-1)>1/4,
$$
using $b>3\pi/2$. The phase lag is positive and smaller than $\pi$ by the bounds just proved. Therefore a sign discrepancy, including an endpoint zero, occurs exactly when that lag reaches the most recent multiple of $\pi$. This proves both tests. In particular, a tail proof of correctness could follow from a lower bound on the explicit remainders $t_n$. The contiguous calculation and the tests above give no such lower bound for all larger integers.
