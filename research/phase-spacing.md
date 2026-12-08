# First-column sign runs from a single Gaussian term

Let $\rho_n=A_n-\delta B_n$. Delete zero terms before counting sign changes, and let $S(N)$ be their number through index $N$. Mark each change by the index of the first nonzero term of the new sign. If the successive marks are $m_j$, then
$$
m_{j+1}-m_j\sim\tfrac12\log m_j,\qquad
S(N)\sim\frac{2N}{\log N}.
$$
Both signs have natural density $1/2$. The argument below uses only the leading saddle approximation at integer indices. Lean verifies the run and count theorems through the finite contour bound below. The density, refined exceptional-set estimates, and arcsine law are manuscript proofs.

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
The bound here is uniform in $k$. It follows from the real-interval and vertical-segment bounds. [Signed-mass proof, Section 1](scalar-amplitude.md)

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

### A finite bound for the upper contour

There is also a direct route to the precision needed for sign runs. For real $x$ sufficiently large, use the actual semicircle coefficient
$$
U(x)=\frac{-i r^{-x}}{4\pi^2}\int_0^\pi F(re^{it})e^{-ixt}\,dt,\qquad r=|s(x)|.
$$
Thus $\rho_n=-4\pi n!\,\Im U(n)$ exactly. Take the angular half-width $L=r/\sqrt{x}$. Bounding the two discarded arcs, integrating the cubic Taylor remainder, and extending the Gaussian integral to the full real line gives
$$
\left|\frac{U(x)}{T(x)}-1\right|\le
(2\pi+2)(1+r+\pi)\sqrt{xr}\,e^{-r^2}
+160e\sqrt{r/x}+\sqrt{8\pi}\,e^{-r^3/8}.
$$
To see the three contributions, put $g(t)=\Re\exp(re^{it})$. At the stationary angle $\theta=\arg s$, $g(\theta)\ge e^{r-1}$. The ODE bounds $F$ polynomially in the principal strip. On the remaining discarded arcs its exponential contribution loses at least $r^2$ from $g(\theta)$, since $x\le r e^r$ and $L=r/\sqrt x$. In the central window, the Gaussian integral has modulus at least $1/\sqrt{xr}$, and local Taylor integration costs at most $160e\sqrt{r/x}$ relative to this lower bound. The two omitted Gaussian tails cost at most $\sqrt{8\pi}\exp(-xr L^2/8)$. Finally $r\sim\log x$, so multiplying the displayed error by $\log x$ still gives a quantity tending to zero. This proves the precision used in Section 3 without the higher-order expansion used later for the exceptional-set estimates.

## 3. One sign change per crossing

Let $t_j$ solve $\Phi(t_j)=j\pi$ for large $j$. If the approximation fails to determine the sign at $n$, including the case $\rho_n=0$, then
$$
\operatorname{dist}(\Phi(n),\pi\mathbb Z)
       = O\!\left(\sqrt{\frac{\log n}{n}}\right).
$$
This uses $|\sin v|\ge(2/\pi)\operatorname{dist}(v,\pi\mathbb Z)$. On $[n-1,n+1]$ the derivative is uniformly asymptotic to $2\pi/\log n$, which dominates the displayed distance. The intermediate value theorem and the mean value theorem thus place the corresponding $t_j$ within $O((\log n)^{3/2}/\sqrt n)=o(1)$ of $n$.

For all sufficiently large indices every undetermined sample lies within $1/4$ of a crossing. Such a neighborhood contains at most one integer. Consecutive crossings diverge in distance because $\Phi'\to0$. Between their neighborhoods there are definite samples, all with the prescribed sign. At each crossing the definite signs on its two sides are opposite. Inserting at most one sample of either sign or deleting it if it is zero produces exactly one change. This remains true if the neighborhood contains no integer. Thus $m_j=t_j+O(1)$ after a constant shift in labeling and $S(N)=\Phi(N)/\pi+O(1)$.

The mean value theorem gives $t_{j+1}-t_j=\pi/\Phi'(\xi_j)$ for an intermediate $\xi_j$. Since $\Phi(2t_j)-\Phi(t_j)\to\infty$, eventually $\xi_j\in[t_j,2t_j]$ and $\log \xi_j\sim\log t_j$. This proves the run-length formula. Pairing consecutive opposite-sign runs now proves density $1/2$ for each sign. Adjacent run lengths have ratio tending to one, the final incomplete pair has length $O(\log N)$, and at most $O(N/\log N)$ samples through $N$ can be zero.

## 4. Counting near-integer crossings by elementary differences

Retaining the cubic term in the same integral improves its error from $O(\epsilon)$ to $O(\epsilon^2)=O(r/n)$ without computing a correction coefficient. Indeed $H^{(4)}=O(nr^3)$ on the fixed neighborhood, by differentiating $e^{re^{it}}$. The scaled exponent has a cubic term $c_n v^3$, $|c_n|=O(\epsilon)$, and a remainder $O(\epsilon^2|v|^4)$. On the logarithmic window the exponential of this perturbation is
$$
1+c_n v^3+O\bigl(\epsilon^2(|v|^4+|v|^6)\bigr).
$$
Integration of the odd term over the symmetric window gives zero, and the Gaussian bounds the remaining integral. The uncertainty radius in the index is therefore $O((\log n)^2/n)$.

Extend the crossing index to a real variable by $t(j)=\Phi^{-1}(\pi j)$. From the saddle equation,
$$
\theta'(x)=\Im\frac{1}{x(1+s)}=-\frac{b}{x|1+s|^2}.
$$
Differentiation of $s/[x(1+s)^2]$ contributes $O(1/(x^2r))$, so $\Phi''(x)\sim-2\pi/(x\log^2 x)$. Inverting gives $t(j)\sim j\log j/2$ and
$$
t''(j)=-\frac{\pi^2\Phi''(t(j))}{\Phi'(t(j))^3}\sim\frac{1}{2j}.
$$

Mark those integers $j\in[J,2J]$ with $\operatorname{dist}(t(j),\mathbb Z)\le\eta$, taking $\eta=C\log J/J$ large enough to cover every undetermined sample. For $1\le k\le K=\lfloor J^{1/3}\rfloor$, put $D_k(v)=t(v+k)-t(v)$. Throughout $J\le v\le2J$, integration of $t''$ gives $ck/J\le D_k'(v)\le C'k/J$. The range of $D_k$ has length $O(k)$. If $j,j+k$ are both marked, then $D_k(j)$ lies within $2\eta$ of an integer. There are $O(k)$ possible integers, and for each one its preimage window has length $O(\eta J/k)$. This permits $O(k+\eta J)$ integer pairs at lag $k$.

In the increasing list of marked indices, at most $1+J/K$ have no predecessor within $K$. Every other mark supplies a pair with lag at most $K$. Hence the number of marks is
$$
O(J/K+K^2+K\eta J)=O(J^{2/3}).
$$
Summing over dyadic blocks shows that through $N$ there are $O((N/\log N)^{2/3})$ undetermined integer samples. This bounds both the number of zeros and the number of disagreements between the residual sign and the explicit leading phase.

## 5. Rows with exactly one linear change

Write $Z_0(N)$ for the number of zero first-column residuals through $N$, and $L_1(N)$ for the number of rows with exactly one linear change after all zeros are deleted. Then
$$
L_1(N)=S(N)+Z_0(N)+O(1)
      =\frac{\Phi(N)}{\pi}+O\big((N/\log N)^{2/3}\big)
      \sim\frac{2N}{\log N}.
$$

To see the first equality, the all-row structure theorem gives one or two linear changes. When the two endpoints are nonzero, their signs determine the parity. A sign switch between adjacent nonzero first-column entries thus gives precisely one one-change row. If $\rho_n=0$ for large $n$, Section 3 gives $\rho_{n-1}\rho_{n+1}<0$. Row $n$ starts with $0,-\rho_{n-1}$ and ends with $\rho_{n-1}$. Row $n+1$ starts with $\rho_{n+1}$ and ends with $\rho_{n-1},0$. These identities follow from the triangle recurrence and right-endpoint rule. The remaining endpoints in each row have opposite signs. This switch through a zero accounts for two one-change rows. Only the initial segment and the last uncompleted switch can affect the bounded term.

## 6. Distribution and size at individual indices

The sequence $\Phi(n)$ is equidistributed modulo $2\pi$. On a complete period in the real index, from $t(2j)$ to $t(2j+2)$, the integer samples have phase mesh asymptotic to $2\pi/\log t(2j)$ uniformly across the period, by the mean value theorem and Section 1. This mesh tends to zero and the number of samples is asymptotic to $\log t(2j)$. For any continuous $2\pi$-periodic function, the unweighted sample average on the period therefore tends to its uniform integral average by Riemann sums. Summing over periods preserves the limit, since the last incomplete period has $O(\log N)$ samples. The estimate of Section 2 now gives the arcsine distribution for $\rho_n/(4\pi n!|T(n)|)$. Its limiting density on $(-1,1)$ is $1/(\pi\sqrt{1-y^2})$.

A fixed enlargement of the exceptional windows in Section 4 gives a set $E$ with $\#(E\cap[1,N])=O((N/\log N)^{2/3})$ such that, as $n\to\infty$ outside $E$,
$$
\frac{(\log n)^2}{n}\log\frac{|\rho_n|}{B_n}\longrightarrow -2\pi^2.
$$
For the sine bound, take $E$ to contain the integers within $D(\log n)^2/n$ of a crossing, with $D$ fixed and sufficiently large. If the distance from $\Phi(n)$ to $\pi\mathbb Z$ is at most $M\log n/n$, then $\Phi'(x)\ge c/\log n$ on $[n-1,n+1]$ for large $n$. The intermediate value and mean value theorems place a crossing within $(M/c)(\log n)^2/n$. Choose $M$ with $2M/\pi$ larger than twice the error constant in the $O(r/n)$ approximation, allowing for $r\sim\log n$, and take $D\ge M/c$. Outside $E$ it follows that
$$
|\sin\Phi(n)|\ge (2/\pi)\operatorname{dist}(\Phi(n),\pi\mathbb Z)>
(2M/\pi)\log n/n.
$$
Thus $|\rho_n|/(4\pi n!|T(n)|)$ lies between $c'\log n/n$ and $2$, and replacing the explicit amplitude by the residual costs only $O(\log n)$ in its logarithm. The pair count in Section 4 applies with the enlarged constant.

For the amplitude itself, take $w>0$ with $we^w=n$. The central probability estimate $n^{-C}\le p_n(w)\le1$ gives $\log(B_n/n!)=n/w-n\log w+O(\log n)$. [Signed-mass proof, Section 3](scalar-amplitude.md)

Put $d=w-a$ and $h=\log(r/a)=\tfrac12\log(1+b^2/a^2)$. Since $w+\log w=a+\log r$, monotonicity gives $d>0$ and $d+\log(1+d/a)=h$. Hence $h/(1+1/a)\le d\le h$ and $a^2d\to 2\pi^2$. Also $\log(r/w)=d$ and $a/r^2-1/w=(ad-b^2)/(r^2w)=O(r^{-3})$. With $r\sim a\sim\log n$, these identities yield
$$
\log\frac{4\pi n!|T(n)|}{B_n}
=n\left(\frac{a}{r^2}-\frac1w-d\right)+O(\log n)
=-(2\pi^2+o(1))\frac{n}{(\log n)^2}.
$$
