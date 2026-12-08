# First-column sign runs from a single Gaussian term

Let $\rho_n=A_n-\delta B_n$. Delete zero terms before counting sign changes, and let $S(N)$ be their number through index $N$. Mark each change by the index of the first nonzero term of the new sign. If the successive marks are $m_j$, then
$$
m_{j+1}-m_j\sim\tfrac12\log m_j,\qquad
S(N)\sim\frac{2N}{\log N}.
$$
Both signs have natural density $1/2$. The argument below uses only the leading saddle approximation at integer indices. It is a mathematical proof in the research manuscript.

## 1. The explicit comparison phase

For large real $x$, take the upper solution $s=a+ib$ of
$s+\log s=\log x+2\pi i$ with $a>0$. Existence and smoothness follow from a real parametrization. For $u>0$ put $b=2\pi-\arctan(1/u)$, $a=ub$, and $r=b\sqrt{1+u^2}$. Then $s=re^{i\theta}$ with $\theta=\arctan(1/u)$. The function $a+\log r$ has strictly positive derivative and tends to infinity. Invert it at $\log x$. Thus $s e^s=x$, $e^a=x/r$, $r\sim a\sim\log x$, $b\to 2\pi$, and $\theta\sim2\pi/r$.

Set
$$
J=x/s-x\log s,\qquad
T(x)=\frac{e^J}{\sqrt{2\pi x(1+s)}},\qquad
\Phi(x)=-\Im J+\tfrac12\arg(1+s).
$$
Use principal logarithms and square roots, so that $T=|T|e^{-i\Phi}$. Differentiating the exact saddle equation gives $s'=s/[x(1+s)]$ and $J'=-\log s$. Consequently
$$
\Phi'(x)=\theta+\tfrac12\Im\frac{s}{x(1+s)^2}\sim \frac{2\pi}{\log x}.
$$
In particular $\Phi$ is eventually strictly increasing, and integration gives $\Phi(x)\sim 2\pi x/\log x$.

## 2. An integer estimate fine enough to separate consecutive samples

Write $F(z)=\sum_{n\ge0}\rho_n z^n/n!$. The ODE and its period identity give
$$
F(z)=2\pi k i\,e^{e^z}+O(1+r)
\quad (|z|=r,\; |\Im z-2\pi k|\le\pi).
$$
The bound here is uniform in $k$. The real-interval and vertical-segment bounds in [the signed-mass proof](scalar-amplitude.md) give it directly.

For a large integer $n$ use $x=n$ and $r=|s(n)|$. Since $F$ has real coefficients, Cauchy's formula gives
$$
\frac{\rho_n}{n!}=\frac{r^{-n}}{\pi}\Re\int_0^\pi F(re^{it})e^{-int}\,dt .
$$
On the right half of this upper semicircle take $z=X+iy$. The strip $0\le y\le\pi$ contributes only the polynomial remainder. At $y\ge3\pi$, the real part of $e^z$ is at most $\exp(\sqrt{r^2-9\pi^2})$. Since $b\le2\pi$, rationalizing the difference of the square roots gives $\sqrt{r^2-9\pi^2}\le a-5\pi^2/(2r)$. Also $\Re(e^s)=e^a\cos\theta=e^a(1-O(r^{-2}))$. The resulting gap from $\Re(e^s)$ is at least $cn/r^2$. On the left half, $\Re(e^z)\le1$. These losses dominate the factor $|k|=O(r)$ and the reciprocal Gaussian width $O(\sqrt{nr})$.

In the remaining strip $\pi\le y\le3\pi$, $k=1$ away from endpoints, which do not affect the integral. Outside $|y-b|\le\eta$ for a sufficiently small fixed $\eta>0$, one has $X=a+O(r^{-1})$ and $\cos y\le1-c_\eta$ for large $n$. This gives a gap $c_\eta n/r$. Inside this neighborhood write $H(t)=e^{re^{it}}-int$. Then $H'(\theta)=0$ and $H''(t)=-z(1+z)e^z$. Here $|z(1+z)e^z|\asymp nr$ and its argument modulo $2\pi$ has magnitude at most $\eta+O(r^{-1})$. Therefore $\Re H''\le-cnr$. Taylor's theorem gives Gaussian decay about $\theta$ throughout the neighborhood.

On $|v|\le\log n$ put $v=\sqrt{nr}(t-\theta)$ and $\epsilon=\sqrt{r/n}$. Since $|H'''|=O(nr^2)$,
$$
H(t)=H(\theta)-\frac{1+s}{2r}v^2+O(\epsilon |v|^3).
$$
The cubic remainder is uniformly $o(1)$ on this window. Using $|e^w-1|\le |w|e^{|w|}$, its integrated contribution is bounded by $O(\epsilon)\int_{\mathbb R}|v|^3 e^{-cv^2}dv$ after the saddle exponential and width have been factored out. The discarded Gaussian tails are $O(e^{-c\log^2 n})$. The complex Gaussian integral is $\sqrt{2\pi r/(1+s)}$, whose modulus tends to $\sqrt{2\pi}$. Since $e^s=n/s$, insertion into Cauchy's formula yields the absolute normalized estimate
$$
\frac{\rho_n}{4\pi n!|T(n)|}
=\sin\Phi(n)+O\!\left(\sqrt{\frac{\log n}{n}}\right).
$$
The positive normalization makes the sign of the left side the actual residual sign, even close to a crossing.

## 3. One sign change per crossing

Let $t_j$ solve $\Phi(t_j)=j\pi$ for large $j$. If the approximation fails to determine the sign at $n$, including the case $\rho_n=0$, then
$$
\operatorname{dist}(\Phi(n),\pi\mathbb Z)
       = O\!\left(\sqrt{\frac{\log n}{n}}\right).
$$
This uses $|\sin v|\ge(2/\pi)\operatorname{dist}(v,\pi\mathbb Z)$. On $[n-1,n+1]$ the derivative is uniformly asymptotic to $2\pi/\log n$, which dominates the displayed distance. The intermediate value theorem and the mean value theorem thus place the corresponding $t_j$ within $O((\log n)^{3/2}/\sqrt n)=o(1)$ of $n$.

For all sufficiently large indices every undetermined sample lies within $1/4$ of a crossing. Such a neighborhood contains at most one integer. Consecutive crossings diverge in distance because $\Phi'\to0$. Between their neighborhoods there are definite samples, all with the prescribed sign. At each crossing the definite signs on its two sides are opposite. Inserting at most one sample of either sign or deleting it if it is zero produces exactly one change. This remains true if the neighborhood contains no integer. Thus $m_j=t_j+O(1)$ after a constant shift in labeling and $S(N)=\Phi(N)/\pi+O(1)$.

The mean value theorem gives $t_{j+1}-t_j=\pi/\Phi'(\xi_j)$ for an intermediate $\xi_j$. Since $\Phi(2t_j)-\Phi(t_j)\to\infty$, eventually $\xi_j\in[t_j,2t_j]$ and $\log \xi_j\sim\log t_j$. This proves the run-length formula. Pairing consecutive opposite-sign runs now proves density $1/2$ for each sign. Adjacent run lengths have ratio tending to one, the final incomplete pair has length $O(\log N)$, and at most $O(N/\log N)$ samples through $N$ can be zero.
