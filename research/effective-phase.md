# An explicit error bound for testing the first corrected sign

Let $u=\log x$, $s=W_1(x)=a+ib$, $r=|s|$, $D=1+s$. Use the upper coefficient $Z$, the Gaussian $T=|T|e^{-i\Phi}$, and the finite moment sum $S_p$ from the [saddle](saddle-draft.md) and [higher-order](sparse-crossings.md) proofs. For $p=2,3,4$,
$$
 u\ge1000\quad\Longrightarrow\quad
 |Z(x)/T(x)-S_p(x)|\le x^{-p-1/2}.
$$
For any integer $p\ge0$ the same estimate holds when $u\ge1000(p+1)^2$.

For integer $n$ write $Y_p(n)=-\operatorname{Im}(e^{-i\Phi(n)}S_p(n))$. The actual scalar residual divided by $4\pi n!|T(n)|$ is $-\operatorname{Im}(e^{-i\Phi(n)}Z(n)/T(n))$. Thus $Y_2(n)\pm n^{-5/2}$ encloses the normalized residual whenever $\log n\ge1000$. If this interval has a strict sign and $Y_1(n)$ has the opposite strict sign, the first correction fails at that row. If their strict signs agree, it succeeds. Both tests use only a finite Lambert $W$ calculation. The cutoff $n\ge2^{1500}$ in the [interval verifier](experiments/certify_far_phase.py) implies the required log bound. It is a sufficient cutoff and is much larger than the existing contiguous table. This test also allows an undecided result.

A sharper Taylor majorant gives an earlier starting row when testing the first correction alone. It yields a uniform error below $2^{-15}$ for every $n\ge20000$. [Moderate-index bound](moderate-bound.md).

## Tail of the circle

For $u\ge1000$, $a>0$: when $a\le0$, $x=r e^a\le(|a|+2\pi)e^a\le2\pi$. Since $r\ge b>\pi$, $a=u-\log r\le u$. Thus $r\le a+2\pi\le2u$ and $a\ge u-\log(2u)\ge0.99u$. In particular $r\ge200$, $a/r\ge1/2$, and $\theta_0=\arg s\in(0,\pi/3)$. Put $G_*=\operatorname{Re}(e^s)=xa/r^2\ge x/(4u)$.

Take $V=u$, $h=\sqrt{r/x}$, $L=V/\sqrt{xr}$, and $v=\sqrt{xr}(\theta-\theta_0)$. On $|\theta-\theta_0|\le L$ the orbit's height differs from $b=2\pi-\theta_0$ by at most $rL=hu<1$. In particular this whole window is in sheet one, between heights $\pi$ and $3\pi$, and lies within the upper semicircle. The sheet formula gives $F(z)=2\pi i\exp(e^z)+E(z)$ with $|E(z)|\le1+r+\pi$ there.

At distance at least $L$ from $\theta_0$, the explicit [off-window lemma](../KnuthGould/ArcLoss.lean) bounds $|F|$ by $1+r+\pi+(r+\pi)\exp(\max(1,G_*-d))$, where
$$
 d=\min\left(\frac{r^2 e^{r-1}L^2}{2\pi},\frac{e^r}8,
                         \frac{\pi^2 e^{r-1}}{4r}\right).
$$
It applies since $\theta_0+r\sin\theta_0=2\pi$. The first entry is at least $u^2/(2\pi e)>u^2/20$, by $x=r e^a\le r e^r$. The other entries exceed $u^2/20$ since $e^r\ge x/r$, $r\le2u$ and $x=e^u$. Also $G_*\ge1+u^2/20$. Normalizing the contour by $T$ multiplies absolute angular-integral errors by $\sqrt{2\pi x|D|}\, e^{-G_*}/(4\pi^2)\le\sqrt{xr}\,e^{-G_*}$. Integrating the off-window bound and the central sheet remainder leaves a relative error at most
$$
 E_{\rm arc}=4\pi(1+r+\pi)\sqrt{xr}\,e^{-u^2/20}\le e^{-u^2/25}.
$$
For the last inequality it suffices that $\log(4\pi(1+2u+\pi)\sqrt{2u})+u/2\le u^2/100$, valid for $u\ge1000$.

## Central Gaussian estimate

Put $\beta=\operatorname{Re}D/(2r)\ge1/4$ and $I=\sqrt{2\pi r/D}$, so $|I|\ge1$. After the normalization above the central exponential on sheet one gives $I^{-1}\int_{-V}^V e^{G(h,v)}\,dv$, where
$$
 B(w)=\exp(s(e^{iw/r}-1)),\qquad
 G(\lambda,v)=\frac{r}{s\lambda^2}
       \left(B(\lambda v)-1-\frac{is\lambda v}{r}\right),\qquad
 G(0,v)=-Dv^2/(2r).
$$
For $|w|\le1$, $|B(w)|\le\exp(e)<16$ because $|s|=r\ge1$. By Cauchy's coefficient estimate its Taylor remainder after degree two is at most $32|w|^3$ for $|w|\le1/2$. Hence $|G(\lambda,v)-G(0,v)|\le32|\lambda||v|^3$ whenever $|\lambda v|\le1/2$.

Write $A_m(v)=[\lambda^m]\exp(G(\lambda,v)-G(0,v))$. On the circle $|\lambda|=(32\max(1,|v|)^3)^{-1}$ the perturbation in the exponent has modulus at most one, so $|A_m(v)|\le e[32\max(1,|v|)^3]^m$. Take $M=2p+1$ and $\nu=32hV^3$. When $\nu<1/4$, truncation after $M$ on the central window contributes at most
$$
 E_{\rm core}=\frac{e\nu^{M+1}}{1-\nu}\sqrt{\pi/\beta}<20\nu^{2p+2}.
$$
The last coefficient is odd in $v$. The full-line normalized Gaussian integral of the retained polynomial therefore equals $S_p(x)$.

To extend that polynomial integral from the window to the whole line, use $|v|^d\le V^{d-1}|v|\exp(\max(0,d-1)(v^2-V^2)/(2V^2))$ for $|v|\ge V$, $d\ge0$. Applying this bound at $d=3m$ and summing a geometric series bounds the missing Gaussian tails by
$$
 E_{\rm poly}=\frac{e e^{-\beta V^2}}
     {V(1-\nu)(\beta-3M/(2V^2))}.
$$
Under either hypothesis of the theorem $3M/(2V^2)\le1/8$, so $E_{\rm poly}\le32 e^{-u^2/4}$. The total error is bounded by $E_{\rm arc}+E_{\rm core}+E_{\rm poly}$.

Since $\log\nu\le -u/2+\log(32\sqrt2)+(7/2)\log u\le-0.47u$ for $u\ge1000$, at orders two, three and four the central bound is at most $20e^{-0.94(p+1)u}$. Adding the two other errors gives the claimed $e^{-(p+1/2)u}$. For general $p$ with $u\ge1000(p+1)^2$ one has $\log(32\sqrt2)+(7/2)\log u\le u/[8(p+1)]$. Indeed the right side is at least $\sqrt{1000u}/8$, which dominates the left side at $1000$ and thereafter by differentiation. This gives $E_{\rm core}\le20e^{-(p+3/4)u}$. The two Gaussian tail bounds again fit inside the stated total.

The [signed displacement theorem](phase-brackets.md) identifies which finite model crossings bracket the true crossing at each order. The [growing-order error bound](exponential-saddle.md) estimates how accurately an integer-row comparison can be made by using many more terms. None of these estimates decides whether the original grid enters infinitely many first-correction discrepancy intervals.
