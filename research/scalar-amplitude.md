# How large are the positive and negative Gould residuals?

Let $B_n$ count all set partitions, let $A_n$ count the Gould subfamily, and put $\rho_n=A_n-\delta B_n$, where $0<\delta<1$ is the Euler–Gompertz integral. In particular $|\rho_n|\le B_n$. Take $A_0=0$ and $A_1=1$. For $s=1$ or $-1$, write $v_n=(s\rho_n)_+=\max(s\rho_n,0)$. The following result estimates the peaks of each sign separately.

**Theorem.** For either choice of $s$,
$$
\limsup_{\substack{n\to\infty\\s\rho_n>0}}
 \frac{(\log n)^2}{n}\log\frac{s\rho_n}{B_n}=-2\pi^2.
$$
In particular both signs occur infinitely often. The estimate gives no lower bound on a prescribed individual residual near a sign change. This proof uses the generating function on circles and the distribution of the Bell coefficients. It does not require a phase formula or a Gaussian expansion at a complex saddle.

## 1. A period and growth on circles

Write $F(z)=\sum\rho_n z^n/n!$ and $G(r)=\sum B_n r^n/n!=\exp(e^r-1)$. The recurrence gives $F'=1+e^zF$, $F(0)=-\delta$ and $|F(x)|\le1$ for real $x\ge0$. Multiplication by $e^{-e^z}$ gives a primitive of $e^{-e^z}$. Its increment on $[z,z+2\pi i]$ is $2\pi i$ by integration of $e^{-w}/w$ around zero, with $w=e^z$. Consequently
$$
F(z+2\pi k i)=F(z)+2\pi k i\,e^{e^z},\qquad k\in\mathbb Z.
$$
On the principal strip $|y|\le\pi$, integrate the ODE from $x$ to $x+iy$. The kernel in the resulting formula has modulus $\exp(e^x(\cos y-\cos t))\le1$ between $0$ and $y$. Thus $|F(x+iy)|\le |F(x)|+|y|$. If $x<0$, integrate on the real interval from zero back to $x$. The kernel has modulus at most one there too. Hence throughout the principal strip $|F(x+iy)|\le1+|x|+|y|$.

Let $M(r)=\max_{|z|\le r}|F(z)|$, and fix $0<\eta<\pi/2$. Put $d=2\pi-\eta$. For $|z|\le r$, write $z=x+iy$. If $|y|\ge d$, then $2r(r-x)\ge y^2$ and $\Re(e^z)\le\exp(r-d^2/(2r))$. If $\pi\le|y|\le d$, then $\cos y\le\cos\eta$ and $\Re(e^z)\le e^r\cos\eta$. For all sufficiently large $r$ the first bound exceeds the second. In the remaining strip $|y|\le\pi$ use the principal-strip bound. Reduction to that strip needs $|2\pi k|\le r+\pi$. The period identity now gives
$$
 \log M(r)\le \exp(r-d^2/(2r))+O(\log r).
$$
For $r>2\pi$, put $x=\sqrt{r^2-4\pi^2}$. At $x+2\pi i$ the imaginary part of $F$ is $2\pi\exp(e^x)$ because $F(x)$ is real. This supplies the matching lower estimate as $\eta\downarrow0$.

## 2. Both signed masses have the same sharp rate

Put $H_s(r)=\sum_{n\ge0}v_n r^n/n!$. For $|z|=r$, the triangle inequality and $2t_+=|t|+t$ imply
$$
  2H_s(r)\ge |F(z)|+sF(r).
$$
At $z=x+2\pi i$, the bounds in Section 1 give $H_s(r)\ge\exp(e^x)$. A finite-radius version is
$$
\frac{r}{e^r}\left(\log H_s(r)-(e^r-1)\right)
   \ge -2\pi^2-\frac{2\pi^4}{x^2}.
$$
Indeed $e^{x-r}\ge1+x-r$, $r-x\le2\pi^2/x$, and $r(r-x)=2\pi^2+(r-x)^2/2$.

For the other direction choose $R=r+r^{-2}$. Cauchy's coefficient bound gives $H_s(r)\le M(R)/(1-r/R)$. Here $\log(1/(1-r/R))=O(\log r)$ and
$$
 r\Big(\exp(R-r-d^2/(2R))-1\Big)\longrightarrow -d^2/2.
$$
Insert the upper bound for $M(R)$, take the upper limit, and let $\eta\downarrow0$. This proves
$$
 \log\frac{H_s(r)}{G(r)}
     =-(2\pi^2+o(1))\frac{e^r}{r}
$$
for each sign.

## 3. From weighted sums to single residuals

Define a probability law by $p_n(r)=B_n r^n/(n!G(r))$. Then
$$
 H_s(r)/G(r)=\sum_n p_n(r)\,v_n/B_n,\qquad 0\le v_n/B_n\le1 .
$$

For the upper bound at a specified $n$, choose $r>0$ with $r e^r=n$. At that radius $p_n(r)\ge n^{-C}$ for an absolute $C$ and all large $n$. To see this, take $M\sim\operatorname{Poisson}(e^r)$ and, conditionally on $M=m$, take $N\sim\operatorname{Poisson}(rm)$. The generating function $\mathbb E u^N=G(ru)/G(r)$ identifies $\mathbb P(N=n)=p_n(r)$. Keep the single term $m=\lfloor e^r\rfloor$. For a Poisson variable of mean $\lambda$, Stirling's formula gives
$$
 \log\mathbb P(X=j)=-\tfrac12\log(2\pi j)
    +j\log(\lambda/j)+j-\lambda+O(1/j).
$$
The last three main terms are $O((j-\lambda)^2/j)$ for $|j-\lambda|\le j/2$. For $M$ the difference in question is at most one. Given $m$, the difference for $N$ is at most $r=O(\log n)$. The two probabilities therefore have product at least $n^{-C}$. Since $p_n(r)v_n/B_n\le H_s(r)/G(r)$, the desired upper bound follows from $r\sim\log n$ and $e^r/r=n/r^2$.

For the lower bound fix $0<\varepsilon<1$. With the same law at a freely varying $r$, the moment generating function is $\mathbb E e^{tN}=\exp(e^{r e^t}-e^r)$. There is a $c_\varepsilon>0$ for which
$$
 \mathbb P\big( |N-r e^r|>\varepsilon r e^r\big)
       \le 2\exp(-c_\varepsilon e^r)
$$
for all sufficiently large $r$. Indeed take $t=h/r$ for the upper tail and $t=-h/r$ for the lower tail. The two exponential Markov bounds have logarithms divided by $e^r$ tending to $e^h-1-h(1+\varepsilon)$ and $e^{-h}-1+h(1-\varepsilon)$. Each is negative for sufficiently small fixed $h>0$.

The tail bound is $o(H_s(r)/G(r))$. Since $v_n/B_n\le1$, at least one $n$ with $|n-r e^r|\le\varepsilon r e^r$ satisfies $v_n/B_n\ge H_s(r)/(2G(r))$. The corresponding indices go to infinity, $\log n/r\to1$, and $n\ge(1-\varepsilon)r e^r$. Their normalized logarithms thus have upper limit at least $-2\pi^2/(1-\varepsilon)$. Let $\varepsilon\downarrow0$ to conclude.

## 4. A coefficient proof suited to Lean

There is also a deterministic way to find the indices in Section 3. Write $a_n=v_n/n!$ and let $P(r)=\max_n a_n r^n$. The maximum exists since the terms tend to zero. For $r>1$, put $u=r-r^{-2}$. Summing a geometric series gives
$$
   (1-u/r) H_s(u)\le P(r)\le H_s(r).
$$
It follows from Section 2 that $\frac{r}{e^r}(\log P(r)-(e^r-1))\to-2\pi^2$ as well. The loss $\log(1-u/r)=-3\log r$ and the radius shift $r-u=r^{-2}$ both vanish at this scale.

Choose any maximizing index $j(r)$ at a positive radius where $P(r)>0$. For each fixed real $h$ the term at that same index gives
$$
   P(r)\exp(hj(r)/r)\le H_s(r\exp(h/r)).
$$
The logarithms of $P(r)$ and $H_s(r)$ are each asymptotic to $e^r$. Since $r\exp(h/r)-r\to h$, dividing the logarithmic comparison by $e^r$ gives an upper bound $(e^h-1)/h$ on the upper limit of $j(r)/(r e^r)$ for $h>0$. For $h<0$ it gives the corresponding lower bound on the lower limit. Taking $h\to0$ proves $j(r)\sim r e^r$. This locates large coefficients for both signs. The inequality $B_jr^j/j!\le G(r)$ then gives the lower bound on the scalar limsup directly at $j(r)$.

For the other direction, a single Dobiński term gives a finite bound at $n=r e^r$, $r\ge1$:
$$
   \log(B_n r^n/n!)\ge e^r-1-3r-\log n-3 .
$$
Take $m=\lfloor e^r\rfloor$. The elementary estimate $\log(k!)\le(k+1)\log k-k+1$ holds for $k\ge1$ by induction and $(k+1)\log(1+1/k)\ge1$. Also $n\log(m/e^r)\ge-2r$, by $\log t\ge1-1/t$, $e^r-m<1$ and $m\ge e^r/2$. Apply the factorial estimate at $m$ and $n$ to $B_n\ge m^n/(e\,m!)$, using $m\log m\le n$ and $\log n=\log r+r$. The logarithmic loss is negligible compared with $e^r/r$. Combining this with the upper bound $v_nr^n/n!\le H_s(r)$ gives the upper half of the scalar theorem.

The same localization implies that for fixed $\varepsilon>0$, each sufficiently late interval $[N,(1+\varepsilon)N]$ contains a large excursion of each sign. Choose $r e^r=(1+\varepsilon/2)N$ in the maximizing-index argument. This restriction on long runs follows from the amplitude calculation alone.
