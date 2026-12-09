# Contiguous verification of the first corrected sign

Write $R(n)=\rho_n/(4\pi n!|T(n)|)$ for the normalized scalar residual and $Y_1(n)$ for the first corrected saddle score. Both scores have the same strict sign at each verified row in the table below. The SHA-256 input consists of one ASCII `+` or `-` for each residual in ascending index order, with no separators or terminal newline.

| Inclusive indices | Block decisions | Direct score decisions | Contour decisions | Disagreements |
| --- | ---: | ---: | ---: | ---: |
| 20,001–1,000,000 | 979,807 | 170 | 23 | 0 |
| 1,000,001–100,000,000 | 98,980,330 | 19,670 | 0 | 0 |

The digests for the two ranges are, respectively, `7453fe1fb9665bc946d4516582557c14582b5860f08f6733e480cb87f2ad3c5c` and `0736982770abad9e277b3a79fcefa47aa4b78b1d6b54ea71cd3659b57c98c72c`. Repeating the first range with 256 rows per phase enclosure gives 978,147 block decisions, 1,830 direct score decisions, 23 contour decisions and the same digest. Together with the [earlier first-column certificate](README.md#certified-first-column-signs-through-row-20000), this gives strict agreement for every printed first-column row from 1 through 100,000,000. Using the scalar sign at index 1 gives exactly one mismatch, at that initial index.

From this directory on GNU/Linux with Python 3, MPFI and MPFR installed, run

```sh
python3 certify_phase_range.py 20001 1000000 --workers 4
python3 certify_phase_range.py 1000001 100000000 --coefficient 1/536870912 --block-size 1024 --workers 4
```

## Certificate

The [uniform error theorem](../moderate-bound.md) gives $|R-Y_1|\le E=2^{-15}$ for $n\ge20000$. For $n\ge10^6$ it gives $E=2^{-29}$, since $r/n\le1.2\log(n)/n<17/10^6$ and
$$
 (17/10^6)^2+90000(17/10^6)^3+8/10^{18}<2^{-29}.
$$
Here $s=W_1(n)=a+ib$, $r=|s|$ and $D=1+s$. Put $\theta=\arg s$ and $T=|T|e^{-i\Phi}$. The [saddle identities](../phase-spacing.md) give
$$
 \theta'=-\frac{b}{x|D|^2}<0,\qquad
 \Phi'=\theta+\tfrac12\Im\frac{s}{xD^2}.
$$
Since $|D|>r>1$ and $\pi>3$, the normalized slope $\Phi'/\pi$ lies between $\theta/\pi-1/(6x)$ and $\theta/\pi+1/(6x)$. On a block $[l,e)$, we enclose $\Phi(l)/\pi$ and both endpoint values of $\theta/\pi$ using MPFI. Multiplying by $2^{50}$ and rounding outwards to integers gives fixed-point bounds. Adding the widened endpoint slopes at each successive row encloses $\Phi(n)/\pi$ throughout the block by monotonicity of $\theta$. Each new block starts from an independently enclosed anchor.

The first coefficient has the partial fraction formula
$$
 C_1=-s/12-1/8+(-t+7t^2-5t^3)/24,\qquad t=1/D.
$$
Thus $|C_1|\le r/12+2/3$ and $|Y_1-\sin\Phi|\le |C_1|/n$. Since $r\le a+b\le\log n+2\pi$, the quantity $C_*=(\operatorname{bitlength}(e)+15)/12$ bounds $|C_1|$ throughout the block. For $u\in\mathbb R$, concavity of sine gives $|\sin(\pi u)|\ge2\operatorname{dist}(u,\mathbb Z)$. If the phase enclosure stays inside one open unit cell at distance greater than $(E+C_*/l)/2$ from both endpoints, the parity of the lower integer endpoint gives the sign of both $Y_1$ and $R$. The implementation rounds the excluded margin upwards.

On every row left over, a fresh MPFI enclosure of $Y_1$ gives the residual sign whenever $|Y_1|>E$. Otherwise a [validated contour quadrature](../contour-certificate.md) encloses the residual directly and computes the prediction separately. Unresolved signs abort the run. The driver checks complete coverage before hashing its sign bytes and reports every disagreement. [Range verification code](certify_phase_range.py)
