# Knuth's Gould-number sign problem

> Earlier research manuscript. Its analytic theorems have manuscript proofs and await independent review. For the exact row theorems see [the project overview](../README.md). The [shorter sign-run proof](phase-spacing.md) and the [separate proof for both signed peaks](scalar-amplitude.md) give independent routes to the main first-column conclusions. The programs used in Section 6 are in [experiments](experiments/).

**Research draft, December 8, 2026.** Lean verifies the exact row structure, the leading first-column sign-run and count laws, and the sharp signed peak rate. This manuscript additionally gives paper proofs for the higher-order correction, derivatives of the interpolated residual phase, and estimates uniform across a row. The asymptotics have no explicit starting index. The [verification report](../docs/verification.md) records the scope of the formal proofs.

## 1. Statement and notation

Let \(B_n\) be the Bell numbers and \(A_n\) the number of partitions of \([n]\) whose last block (ordered by least element) is a singleton, with \(A_0=0\). Put

\[
\delta=\int_0^\infty\frac{e^{-v}}{1+v}\,dv=eE_1(1),\qquad \rho_n=A_n-\delta B_n.
\]

Knuth's TAOCP 4, §7.2.2.1, exercise 190 asks to study the residual signs. His answer reports long alternating runs and a banded triangular sign pattern. Powers (2026) proved unbounded oscillation, leaving the size and phase of those oscillations open.

For the Bell and Gould triangles, write \(R_{n,k}=A_{n,k}-\delta B_{n,k}\), \(1\le k\le n\). The entries satisfy

\[
R_{n,k}=R_{n,k+1}+R_{n-1,k}\quad(k<n),\qquad R_{n,n}=R_{n-1,1}\quad(n\ge3).
\]

The first row is \((-\delta)\), the second \((1-2\delta,1-\delta)\). The exception \(A_{1,1}=0\) is Knuth's triangle convention; \(A_1=1\) as a sequence value. For \(n\ge2\), \(R_{n,1}=\rho_n\).

## 2. An all-row structural theorem

**Theorem 1.** Every row \(n\ge2\) has both positive and negative entries, and exactly two cyclic sign changes after zero entries are deleted. Equivalently, it has one or two linear sign changes. For \(n\ge3\), if \(\rho_n\rho_{n-1}\ne0\), it has one linear change if and only if the two residuals have opposite signs.

**Proof.** Strict Jensen inequality applied to the exponential probability measure gives \(1/2<\delta<1\), so row 2 has one sign change. Suppose a row has at most two changes. The next row is obtained, in reverse order, by starting with the previous first entry and adding the previous entries in reverse order. If the starting entry is zero, the initial nonzero partial sum has the sign of the first nonzero summand. Thereafter each constant-sign summand block can cause at most one change, hence at most two changes in total. If the starting entry is nonzero and the previous row has zero or two changes, its last nonzero entry has the same sign as its first, so the initial block cannot cause a change, and at most two later blocks can. If the previous row has one change, there are at most two summand blocks. This proves the upper bound by induction, also when there are zeros. A row of only one weak sign would force all later rows to have that weak sign (the recurrence has nonnegative coefficients). This contradicts unbounded oscillation of \(\rho_n\), proved by Powers or by Theorem 2 below. Thus both signs occur. A circular binary word containing both signs and at most two linear changes has exactly two cyclic changes. The endpoint rule follows from parity. QED.

This elementary recurrence argument needs no asymptotic threshold, numerical verification, or irrationality hypothesis.

## 3. Exact continuous phase and a two-term asymptotic expansion

Let \(s=s(x)=W_1(x)\), the solution of \(s+\log s=\log x+2\pi i\) for large positive real \(x\), with the principal logarithm. Write \(s=a+ib=re^{i\theta_0}\). Then \(r\sim\log x\), \(b=2\pi-\theta_0\), and \(\theta_0\sim2\pi/r\). Define

\[
T(x)=\frac{\exp(x/s-x\log s)}{\sqrt{2\pi x(1+s)}},\qquad
\Phi(x)=x\arg s-\operatorname{Im}(x/s)+\tfrac12\arg(1+s),
\]

where the square root is principal, and \(T=|T|e^{-i\Phi}\) with unwrapped phase. Set

\[
C(s)=-\frac{2s^4+9s^3+16s^2+6s+2}{24(1+s)^3}.
\]

The residual exponential generating function is the entire function

\[
F(z)=\sum_{n\ge0}\rho_n z^n/n!
=e^{e^z}\left(\int_0^z e^{-e^t}\,dt-E_1(1)\right).
\]

For real \(x\) sufficiently large define

\[
Z(x)=\frac{r^{-x}}{4\pi^2 i}\int_0^\pi F(re^{i\theta})e^{-ix\theta}\,d\theta.
\]

**Theorem 2.** For all large real \(x\), \(Z\ne0\), and

\[
Z(x)=T(x)\left(1+\frac{C(s)}x+O(r^2/x^2)\right).
\]

There is an unwrapped smooth phase \(\Psi=-\arg Z\), with

\[
\begin{split}
\Psi&=\Phi-\operatorname{Im}C(s)/x+O(r^2/x^2),\\
\Psi'&=\Phi'+O(r/x^2),\\
\Psi''&=-\frac{b}{x|1+s|^2}+O(x^{-2}).
\end{split}
\]

In particular \(\Psi'\sim 2\pi/\log x>0\), \(\Psi''\sim-2\pi/(x\log^2x)<0\). For every sufficiently large integer \(n\), exactly,

\[
\rho_n=4\pi n!|Z(n)|\sin\Psi(n).
\]

### Proof: localization to the first nonreal saddle

The monodromy identity is

\[
F(z+2\pi ki)=F(z)+2\pi ki e^{e^z},\qquad k\in\mathbb Z,
\]

because \(\oint e^{-u}du/u=2\pi i\) on a counterclockwise unit loop. On the principal horizontal strip, \(F(z)=-e^w E_1(w)\), \(w=e^z\). The principal analytic continuation of \(e^w E_1(w)=\int_0^\infty e^{-u}/(w+u)\,du\) can be represented on a ray of angle \(\pi/4\) if \(0\le\arg w\le\pi\), and on angle \(-\pi/4\) if \(-\pi\le\arg w\le0\). This follows by contour rotation first for positive \(w\) and then by analytic continuation. On either ray \(|w+u|\ge c(|w|+|u|)\), and the absolute integral is \(O(1/|w|)\) for \(|w|\ge1\) and \(O(1+|\log|w||)\) for \(|w|\le1\). Both lateral limits are bounded. Thus on \(|z|=r\), uniformly, with \(|\operatorname{Im}z-2\pi k|\le\pi\),

\[
F(z)=2\pi ki e^{e^z}+O(1+r).
\]

On the upper right semicircle, the strip \(k=0\) has no exponential term. For \(k\ge2\), \(y=\operatorname{Im}z\ge3\pi\) and

\[
\operatorname{Re}(e^z)\le\exp\sqrt{r^2-9\pi^2}\le \operatorname{Re}(e^s)-c x/r^2.
\]

Indeed \(a=r-b^2/(2r)+O(r^{-3})\), \(b=2\pi+O(r^{-1})\), \(\cos b=1+O(r^{-2})\), and \(e^a=x/r\). On the upper left semicircle \(\operatorname{Re}(e^z)\le1\). In the right semicircle's remaining strip \(\pi\le y\le3\pi\), outside a fixed small neighborhood of \(b\), \(\cos y\) is uniformly bounded below 1 and \(\operatorname{Re}z=a+O(1/r)\); hence there is a gap \(c x/r\) from \(\operatorname{Re}(e^s)\). Inside that neighborhood \(H(\theta)=e^{re^{i\theta}}-ix\theta\) has \(H'(\theta_0)=0\) and \(\operatorname{Re}H''\le-cxr\), by the explicit formula \(H''=-z(1+z)e^z\). It follows by integration of this bound that the contribution away from \(|\theta-\theta_0|\le\log x/\sqrt{xr}\) is exponentially small on the Gaussian integral scale (also with any fixed polynomial weight in \(\theta\)). The polynomial remainder \(O(1+r)\) in the strip formula is negligible on this scale. These estimates are for real \(x\), not merely integers.

### Proof: local expansion

Put \(u=\theta-\theta_0\), \(B=x(1+s)\), \(P=1+3s+s^2\), \(Q=1+7s+6s^2+s^3\). At the saddle,

\[
H''=-B,\quad H'''=-ixP,\quad H''''=xQ.
\]

For each fixed \(j\ge2\), the \(j\)-th derivative on the fixed neighborhood is \(O(xr^{j-1})\); this follows by applying \(iz\,d/dz\) repeatedly to \(e^z\). Scale \(v=\sqrt{xr}\,u\), \(\epsilon=\sqrt{r/x}\). The cubic, quartic and quintic terms are respectively \(O(\epsilon |v|^3),O(\epsilon^2|v|^4),O(\epsilon^3|v|^5)\); the sixth-order remainder is \(O(\epsilon^4|v|^6)\). On the stated logarithmic window the Taylor expansion of the exponential through order \(\epsilon^3\) has integrable error \(O(\epsilon^4)\) times a fixed polynomial in \(|v|\) against Gaussian decay. More explicitly, the error is bounded by \(C\epsilon^4(1+|v|^{12}+|v|^{20})e^{-c v^2}\): all omitted products have order at least four, and the exponential Taylor remainder is bounded by the fourth power of the perturbation times its exponential, whose real growth is absorbed into the Gaussian since \(\epsilon\log x\to0\). The odd terms integrate to zero on the symmetric window. The Gaussian tails can be extended to the full line. Its variance is \(B^{-1}\), since \(\operatorname{Re}B>0\). The first surviving corrections are

\[
\frac{H''''}{8B^2}+\frac{5(H''')^2}{24B^3}
=\frac1x\left(\frac{Q}{8(1+s)^2}-\frac{5P^2}{24(1+s)^3}\right)=C(s)/x.
\]

The leading Gaussian integral is \(T(x)\) with the normalization in \(Z\). This proves its two-term expansion, including the absolute remainder normalized by \(|T|\). In particular \(Z/T\to1\) and the phase is well defined for large \(x\).

### Proof: differentiated phase estimates without differentiating a big-O

Define for independent real \(x,r\)

\[
U(x,r)=\frac{r^{-x}}{2\pi}\int_0^\pi F(re^{i\theta})e^{-ix\theta}\,d\theta.
\]

Thus \(U(x,r(x))=2\pi i Z(x)\). Integration by parts gives the exact boundary formula

\[
\partial_r U=\frac{r^{-x-1}}{2\pi i}\big(F(-r)e^{-i\pi x}-F(r)\big).
\]

The boundary values are \(O(r+1)\) and their first derivatives are bounded (use \(F'=e^zF+1\)). At \(r=r(x)\), \(U_r/U\), \(U_{xr}/U\), \(U_{rr}/U\) are exponentially small, up to polynomial factors, by the localization estimate. Also \(s'=s/[x(1+s)]\) gives \(r'=O(x^{-1})\), \(r''=O(x^{-2})\). Hence the boundary contributions to the first and second total logarithmic derivatives are negligible.

Use brackets for the complex normalized integral with weight \(F(re^{i\theta})e^{-ix\theta}\), and let \(\mu_j=\langle(\theta-\theta_0)^j\rangle\). The same local expansion with powers of \(u\) yields

\[
\mu_1=\frac{H'''}{2B^2}+O(r/x^2)=-\frac{iP}{2x(1+s)^2}+O(r/x^2),\qquad
\mu_2=B^{-1}+O(x^{-2}).
\]

For \(\mu_1\), only the cubic perturbation contributes at first order; the order-two perturbations are even and vanish against \(u\). The normalized error is \(O(\epsilon^3/\sqrt{xr})=O(r/x^2)\), including the denominator correction. For \(\mu_2\), the cubic term is odd, and the correction is \(O(\epsilon^2/(xr))=O(x^{-2})\).

At fixed radius, \(\partial_x\log U=-\log r-i\langle\theta\rangle\) and \(\partial_x^2\log U=-(\mu_2-\mu_1^2)\). The boundary formula makes these valid along the chosen radius up to exponentially small errors. It follows that

\[
\frac{d}{dx}\log Z=-\log s-\frac{P}{2x(1+s)^2}+O(r/x^2)=\frac{d}{dx}\log T+O(r/x^2),
\]

where the last equality uses \((x/s-x\log s)'=-\log s\). Also

\[
-\operatorname{Im}\frac{d^2}{dx^2}\log Z=\operatorname{Im}(B^{-1})+O(x^{-2})=-b/(x|1+s|^2)+O(x^{-2}).
\]

Taking the negative imaginary parts gives the phase derivatives claimed in the theorem. Finally for integer \(n\), the lower semicircle in the Cauchy integral is the conjugate of the upper semicircle, giving \(\rho_n=-4\pi n!\operatorname{Im}Z(n)\) exactly. QED.

## 4. Exact transition locations, spacing, and exceptional indices

Let \(x_j\) solve \(\Psi(x_j)=j\pi\) for each sufficiently large integer \(j\). Strict monotonicity gives uniqueness. The roots are eventually more than two units apart. On the integers strictly between \(x_j\) and \(x_{j+1}\) the residual sign is \((-1)^j\); equality with a root gives zero. Thus, after deleting zeros, there is exactly one observed sign transition per real crossing, and the number of nonzero integer entries in that run is exactly

\[
\lceil x_{j+1}\rceil-\lfloor x_j\rfloor-1.
\]

For nonintegral gaps this is one of the two integers bracketing the gap. The real gaps are eventually strictly increasing: the smooth inverse \(x(j)\) satisfies \(x''(j)=-\pi^2\Psi''/(\Psi')^3>0\). In fact

\[
x''(j)\sim\frac1{2j},\qquad x_{j+1}-x_j=\frac{\pi}{\arg W_1(x_j)}+O(\log x_j/x_j)\sim\tfrac12\log x_j.
\]

For the error term in the gap formula, use \(\Phi'=\theta_0+\tfrac12\operatorname{Im}(s/[x(1+s)^2])=\theta_0+O(1/(xr^2))\), \(\theta_0'=\operatorname{Im}(1/[x(1+s)])=O(1/(xr^2))\), and the bound for \(\Psi'-\Phi'\) in Theorem 2, on an interval of length \(O(r)\). The count \(S(N)\) of sign changes through index \(N\), ignoring zeros, satisfies

\[
S(N)=\Phi(N)/\pi+O(1)\sim2N/\log N.
\]

Let \(\xi_j\) instead solve \(\Phi(\xi_j)=j\pi\). Partial fractions give

\[
C(s)=-s/12-1/8-1/[24(1+s)]+7/[24(1+s)^2]-5/[24(1+s)^3],
\]

so \(\operatorname{Im} C=-b/12+O(r^{-2})\). In particular the exact crossings occur earlier than the leading approximation:

\[
x_j=\xi_j+\frac{\operatorname{Im}C(s(\xi_j))}{\xi_j\Phi'(\xi_j)}+O(\log^3\xi_j/\xi_j^2)
=\xi_j-(1+o(1))\frac{\log\xi_j}{12\xi_j}.
\]

This follows by the mean value theorem and the differentiated phase estimates; initially \(x_j-\xi_j=O(r/x)\), then substitution gives the displayed remainder. Thus the leading sign formula can fail only in narrow intervals immediately **before** its predicted crossings. The exact phase determines every sign, but this implicit integral characterization is not a finite elementary rounding formula and does not decide whether an equality with an integer can ever occur.

An explicit expansion for the indexed crossings is

\[
x_j=\frac j2\left(\log(j/2)+\frac{4\pi^2}{3\log(j/2)}+O(\log^{-2}j)\right).
\]

To see this, continue \(w(t)+\log w(t)=\log x+t\) from \(w(0)=W_0(x)=w\) to \(t=2\pi i\). On this fixed segment \(w(t)=w+O(1)\), \(w'(t)=w(t)/(1+w(t))\). For \(J(t)=x/w(t)-x\log w(t)\), one has \(J'=-x/w(t)\), \(J''=x/[w(t)(1+w(t))]\), \(J'''=-x(1+2w(t))/[w(t)(1+w(t))^3]\), \(J^{(4)}=O(x/w^4)\). Taylor expansion gives \(\Psi(x)/\pi=2e^w(1-4\pi^2/(3w^2)+O(w^{-3}))\). Inverting at \(x_j\) gives the claim. An additive shift in the integer labeling of crossings only affects this formula by \(O(\log j)\).

### Discrepancy and near-integer crossings

On \(J\le j\le2J\), the second derivative of \(h x(j)\) is comparable to \(h/J\). Van der Corput's second-derivative estimate gives \(\left|\sum e^{2\pi i h x_j}\right|\ll\sqrt{Jh}+\sqrt{J/h}\). Erdős–Turán with cutoff \(\lfloor J^{1/3}\rfloor\) therefore bounds the counting discrepancy of fractional parts of the exact crossings by \(O(J^{2/3})\), uniformly in the interval on the unit circle. A disagreement between the leading phase sign and the true sign can only occur within \(O(1/J)\) of one of these exact crossings. The same is true of exact zero integer samples. Thus by summation over dyadic blocks, both the number of leading-sign disagreements and the number of zero residuals through \(N\) are \(O((N/\log N)^{2/3})\). This does not prove there are no such indices.

The number of rows with exactly one linear sign change is \(2N/\log N\,(1+o(1))\), by Theorem 1, the first-column sign count, and the zero bound. Every other row except the first has two linear changes. In particular their fraction tends to one.

### Distribution and amplitude

For a continuous \(2\pi\)-periodic function \(g\), the average of \(g(\Psi(n))\) over each sufficiently late complete phase period tends to its uniform integral on \([0,2\pi]\). Indeed the mesh tends to zero, and \(\Psi'\) varies by a relative \(o(1)\) across a period of length \(O(\log n)\). Summing these period averages, with a final incomplete period of length \(O(\log N)\), proves equidistribution of \(\Psi(n)\) modulo \(2\pi\). Thus the normalized residual \(\rho_n/(4\pi n!|Z(n)|)\) has the arcsine limiting distribution on \([-1,1]\); each sign has density \(1/2\).

For completeness, the principal Bell saddle is \(w=W_0(n)\) and

\[
B_n\sim e^{-1}n!\frac{\exp(n/w-n\log w)}{\sqrt{2\pi n(1+w)}}.
\]

The same Taylor expansion of \(J(t)\) as above gives \(\operatorname{Re}(J(2\pi i)-J(0))=-2\pi^2 n/[w(1+w)]+O(n/w^3)\). Consequently the exact positive amplitude relative to \(B_n\) has sharp exponential rate

\[
\frac{\log^2 n}{n}\log\frac{4\pi n!|Z(n)|}{B_n}\longrightarrow-2\pi^2.
\]

The corresponding limsup for the absolute residual is the same (use phase equidistribution). In fact outside \(O((N/\log N)^{2/3})\) exceptional integer indices through \(N\), distance from an exact crossing is at least \(c/j\) on each dyadic block, so \(|\sin\Psi(n)|\gg1/n\). There the logarithmic rate for the absolute residual converges to the same value. Since \(n!|Z(n)|\) grows faster than any power, \(|\rho_n|\to\infty\) along this density-one set. This argument does not establish the same assertion on every integer.

## 5. Uniform refined phase across the triangle

**Theorem 3.** Put \(s=W_1(n)=a+ib\), \(r=|s|\), \(q=(k-1)/n\). Uniformly for \(1\le k\le n\),

\[
\frac{R_{n,k}}{4\pi n!|T(n)|e^{-qa}}
=-\operatorname{Im}\left[e^{-i(\Phi(n)+qb)}\left(1+\frac{D(s,q)}n\right)\right]+O(r^4/n^2),
\]

where

\[
D(s,q)=C(s)+\tfrac12(q^2-q)s^2+\frac{qs-q^2s^2}{2(1+s)}-\frac{qs(1+3s+s^2)}{2(1+s)^2}.
\]

In particular the phase \(\Theta_n(q)=\Phi(n)+qb-\arg(1+D(s,q)/n)\) determines the sign of all but at most two cells in every sufficiently large row. The error is uniform even at near-zero phases. When two transitions lie in the row interior, their continuous phase locations differ by \(\pi n/b+O(r^2)\) in column coordinates, and the actual transitions lie at the corresponding neighboring integer columns, with possible exact zeros.

**Proof.** The defining restriction for column \(k\) is that none of elements \(2,\dots,k\) share a block with 1. Inclusion-exclusion, gluing selected elements to 1, gives

\[
R_{n,k}=\sum_{j=0}^{k-1}(-1)^j\binom{k-1}{j}\rho_{n-j}-\mathbf 1_{k=n}(-1)^{n-1}.
\]

The last correction is the single spurious singleton when the quotient has one point. Put \(m=k-1\). The sum is \(n![z^n]F(z)P_{n,m}(z)\) with multiplier

\[
P_{n,m}(z)=\sum_{j=0}^m\binom mj(-z)^j(n-j)!/n!=\frac1{n!}\int_0^\infty e^{-t}t^n(1-z/t)^m\,dt.
\]

On \(|z|=r\), uniformly in \(0\le m\le n-1\),

\[
P_{n,m}(z)=e^{-qz}\left(1+\frac{(q^2-q)z^2}{2n}+O(r^4/n^2)\right).
\]

Here is a uniform proof of that estimate. For \(T_*\sim\mathrm{Gamma}(n+1,1)\) write \(y=(T_*-n)/n\). Outside \(|T_*-n|\le\sqrt n\log n\), use \(t^n|1-z/t|^m\le(t+r)^n\) and shift by \(r\). The gamma tail bound from its moment generating function gives absolute error \(e^r O(e^{-c\log^2n})\), negligible even relative to \(|e^{-qz}|\ge e^{-r}\). On the central window, set \(f(y)=e^{qz}(1-z/[n(1+y)])^m\). Differentiation gives

\[
\begin{split}
f(0)&=1-qz^2/(2n)+O(r^4/n^2),\\
f'(0)&=qz+O(r^3/n),\\
f''(0)&=q^2z^2-2qz+O(r^4/n).
\end{split}
\]

The derivatives through order four on this window are \(O(r^j)\) for order \(j\), since the logarithm of \(f\) is \(o(1)\) there and its derivatives are \(O(r)\). Taylor through cubic, with gamma moments \(Ey=1/n\), \(Ey^2=1/n+2/n^2\), \(Ey^3=O(n^{-2})\), \(Ey^4=O(n^{-2})\), gives the claimed estimate. Truncation of these moments is negligible by the gamma tail estimate and fixed higher moments.

Use this multiplier in the saddle analysis of Theorem 2. For amplitude \(G=e^{-qz}\) on the circle, \(G'/G=-iqs\), \(G''/G=qs-q^2s^2\) at the saddle, with derivatives taken in \(\theta\). In addition to \(C(s)/n\), the order-one correction consists of \((q^2-q)s^2/(2n)\) from the multiplier, \((G''/G)/(2B)\), and \((G'/G)H'''/(2B^2)\). These are exactly the terms in \(D/n\). To control the error, the scaled amplitude derivatives are \(O(\epsilon^j)\), \(\epsilon=\sqrt{r/n}\), after dividing by \(G(\theta_0)\); the odd contributions through degree three cancel as before. The multiplier's additional order-\(r^2/n\) term has the same derivative bounds times \(O(r^2/n)\), so its unretained Gaussian corrections are \(O(r^3/n^2)\). The uniform multiplier remainder contributes \(O(r^4/n^2)\) on the normalized scale. On remote arcs the possible factor \(e^{2r}\) is absorbed by the tail bounds. The bounded diagonal correction is negligible since \(\log(n!|T|e^{-qa})=n\log(n/r)-n+O(n/r+\log n+r)\). Combining the upper and lower saddles gives the theorem.

Finally \(D,D_q=O(r^2)\) uniformly, and \(b=2\pi-\theta_0\). Therefore \(\Theta'_n=b+O(r^2/n)\) and the total phase span is less than \(2\pi-c/r\) and greater than \(\pi\) for sufficiently large \(n\). The normalized error allows an ambiguous sign only within \(O(r^4/n^2)=o(1/n)\) of an integer multiple of \(\pi\). Such neighborhoods contain at most one grid cell each, and the expanded span contains at most two multiples. This proves the two-cell bound and the spacing assertion. The exact all-row theorem is stronger in structural scope and did not require this expansion. QED.

## 6. Reproducible finite check

Run from the `research/experiments` directory:

```sh
python certify_delta.py
g++ -O3 verify.cpp -lgmpxx -lgmp -o verify
./verify 5000
python analyze.py
```

Requirements: Python 3; C++ compiler with GMP/GMPXX headers and libraries; NumPy, SciPy and pandas for the optional floating-point analysis only. The integer verification itself does not rely on floating-point arithmetic. `certify_delta.py` constructs a rational enclosure \(L/2^{5000}<\delta<U/2^{5000}\), with \(U-L=1\), by bounding the power series for \(\log 2\), \(e\), and the integral for \(E_1(1)\). The integer interval recurrence in `verify.cpp` then propagates both endpoints; a positive lower endpoint or a negative upper endpoint certifies a sign. `samples.csv` contains floating-point logarithms for numerical illustration only. `row_signs.csv` contains the integer-certified row summaries.

The run through row 5000 certified all 12,502,500 cells: row 1 is negative, 1,265 rows have one sign change, and 3,734 have two. No cell had an ambiguous interval sign. A separate 128-bit outward-rounded interval replay compares both predicted signs with the integer certificate at all 9,901 first-column indices from 100 through 10,000. The leading phase disagrees only at index 275. The first correction agrees throughout the range. The replay brackets the unique first upper saddle and verifies that every prediction interval excludes zero. See [the phase certificate](experiments/README.md#certified-first-column-signs-through-row-20000). The sampled corrected normalized residual errors are much smaller than the leading errors, as reported by `analyze.py`. A later certified first-column replay covers all printed rows through 20,000, including a second leading mismatch above row 100 at row 18,348. The [corrected crossing analysis](corrected-crossings.md) and [higher-order sign test](sparse-crossings.md) give the subsequent theoretical improvements.

## References and status

- D. E. Knuth, *The Art of Computer Programming*, vol. 4, fascicle 5 (2019), §7.2.2.1, exercises 188–190, especially answer 190.
- T. Mansour, [Interview with Don Knuth](https://ecajournal.haifa.ac.il/Volume2021/ECA2021_S3I9.pdf), Enumerative Combinatorics and Applications 1 (2021), S3I9, p. 4.
- W. Asakly et al., Set partition asymptotics and a conjecture of Gould and Quaintance, J. Math. Anal. Appl. 416 (2014), 672–682.
- M. R. Powers, [Unbounded Oscillation of Euler-Gompertz Diophantine Errors from Bell and Gould Numbers](https://arxiv.org/abs/2606.20721), June 2026.

The original exercise is open-ended: it requests an explanation of a sign pattern. The exact cyclic structure, precise decreasing-frequency phase, transition locations, and uniform asymptotic bands directly address it. The remaining finer questions include the existence of exact zeros, whether the residual magnitude tends to infinity without any exceptional subsequence, explicit analytic thresholds, and a closed elementary or Lambert-W-only rounding formula valid at every integer. The latter questions are not asserted in this draft. An independent proof audit and broader literature search remain necessary before claiming publication priority.
