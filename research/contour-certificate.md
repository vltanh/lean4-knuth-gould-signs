# A direct interval certificate at a single integer row

The first complex saddle gives a finite numerical test for the sign of the actual scalar residual $\rho_n=A_n-\delta B_n$. The computation integrates a short arc of an elementary function, with explicit bounds for the rest of the contour and for the quadrature error. It requires no numerical value of $\delta$, no triangle entries and no unspecified asymptotic starting index. The bounds can also return an undecided row.

Run the following command from the repository root on GNU/Linux with MPFI and MPFR installed:

```sh
python3 research/experiments/certify_local_phase.py 275 18348 20001 1000000 100000000
```

| Scalar index | Leading sign | First corrected sign | Certified residual sign | Quadrature panels |
| ---: | :---: | :---: | :---: | ---: |
| 275 | + | − | − | 256 |
| 18,348 | − | + | + | 256 |
| 20,001 | − | − | − | 32 |
| 1,000,000 | + | + | + | 32 |
| 100,000,000 | − | − | − | 64 |

At row 18,348 the certificate also gives $|\rho_n|/(4\pi n!|T(n)|)\ge 2^{-18}$ for the Gaussian model $T$ in the [saddle proof](saddle-draft.md). The [series certificate](series-signs.md) independently gives the same positive sign. The table reports individual indices.

## Bounding the discarded arc

Write $s=W_1(n)=a+ib=r e^{i\theta_0}$ with $a>0$, put $D=1+s$, $\sigma=\sqrt{nr}$ and $G=\operatorname{Re}(e^s)=na/r^2$. Choose $V>0$ so that $I=[\theta_-,\theta_+]$ with $\theta_\pm=\theta_0\pm V/\sigma$ is inside $(0,\pi/2)$ and $\pi<r\sin\theta_-\le r\sin\theta_+<3\pi$. Define
$$
 g(t)=e^{r\cos t}\cos(r\sin t),\quad K=\left\lfloor\frac{r+\pi}{2\pi}\right\rfloor,
 \qquad M=\max\{1,g(\theta_-),g(\theta_+),M_2\},
$$
where $M_2=\exp(\sqrt{r^2-9\pi^2})$ is omitted when $r<3\pi$. Let $Z$ denote the upper-contour coefficient in the saddle proof and
$$
 Z_I=\frac{r^{-n}}{2\pi}\int_I \exp\!\big(e^{r e^{it}}-int\big)\,dt .
$$
Then
$$
 \left|\frac{Z-Z_I}{T}\right|
 \le \sqrt{\frac{n|D|}{2\pi}}\left[\pi K e^{M-G}
                  +\frac{1+r+\pi}{2} e^{-G}\right].
$$

Indeed, throughout the upper semicircle the residual generating function differs from $2\pi i k\exp(e^z)$ by at most $1+r+\pi$, with $k$ the nearest integer to $\operatorname{Im}z/(2\pi)$. At a tie either lateral choice suffices. This is the monodromy identity and the [principal strip bound](../KnuthGould/Localization.lean). Here $0\le k\le K$, and the $k=0$ strip contributes only this bounded remainder. On the left half, $g\le1$. On the right half with $k\ge2$, the height is at least $3\pi$, so $g\le M_2$.

On the first strip of the right half, write $q(t)=t+r\sin t$. This is increasing, $q(\theta_0)=2\pi$ and $g'(t)=-r e^{r\cos t}\sin q(t)$. The part before the saddle has $\pi\le q\le2\pi$, where $g$ increases. It decreases for $2\pi\le q\le3\pi$. If $q\ge3\pi$ then $5\pi/2\le r\sin t\le3\pi$, so $g(t)\le0<G$. This also proves $g\le G$ on the central window. Away from that window the first-strip exponent is bounded by $M$. Integrate these pointwise bounds over at most $\pi$ radians and divide by $|T|=r^{-n}e^G/\sqrt{2\pi n|D|}$. In the code $\exp(M-G)$ is bounded by the sum of the exponentials of the listed candidates minus $G$, and $K$ by $(r+\pi)/(2\pi)$.

## Enclosing the central integral

Set $t=\theta_0+v/\sigma$, $z=r e^{it}$. Define $f(v)=e^{g(t)-G}\sin(nt-\operatorname{Im}e^z)$. The normalized contribution to the residual sign is
$$
 -\operatorname{Im}(Z_I)/|T|=\sqrt{\frac{|D|}{2\pi r}}\int_{-V}^V f(v)\,dv .
$$
The complex function $E(v)=\exp(e^z-G-int)$ has modulus at most one and $f=-\operatorname{Im}E$. To bound its eighth derivative, let $P_k$ be the Touchard polynomials $P_0=1$, $P_{k+1}=z(P_k+P_k')$. Denote the exponent by $H=e^z-G-int$. For $k\ge2$,
$$
 H^{(k)}=\sigma^{-k} i^k e^z P_k(z),\qquad
 |H^{(k)}|\le L_k=\sigma^{-k}e^{r\cos\theta_-}P_k(r).
$$
This follows by angular differentiation and the nonnegative coefficients of $P_k$. Also $H'(0)=0$ because $s e^s=n$, hence $|H'|\le L_1=VL_2$. Set $B_0=1$ and
$$
 B_{k+1}=\sum_{i=0}^k\binom{k}{i}L_{i+1}B_{k-i}.
$$
Differentiating $E'=H'E$ gives $|f^{(8)}|\le |E^{(8)}|\le B_8$.

Apply the four-point Gauss–Legendre rule on panels of common width $d$. On a single panel the error has absolute value at most
$$
 d^9\frac{(4!)^4}{9(8!)^3}B_8.
$$
For completeness, integrate the degree-seven Hermite interpolant at the four nodes, matching both values and first derivatives. Its integral is the quadrature sum by degree-seven exactness. The pointwise interpolation error is bounded by $B_8/8!$ times the product of squared distances to the nodes. The monic nodal polynomial on $[-1,1]$ is $(35u^4-30u^2+3)/35$. The integral of its square is $(8/35)^2(2/9)$, giving the stated constant after rescaling. Multiplying the summed bound $2V d^8(4!)^4 B_8/[9(8!)^3]$ by $\sqrt{|D|/(2\pi r)}$ bounds the normalized quadrature error.

The implementation adds the arc and quadrature bounds to the outward-rounded MPFI enclosure of the central integral. It reports a strict sign only if that expanded interval excludes zero, using $\rho_n=-4\pi n!\operatorname{Im}Z(n)$. If the margin is unresolved it refines up to the chosen panel budget. The window size and working precision can also be supplied on the command line. The first corrected and leading phases are evaluated separately for comparison. [Implementation](experiments/certify_local_phase.py)
