# A finite rational sign certificate for a single Gould residual

For the scalar residual $\rho_n=A_n-\delta B_n$, the following single rule certifies a strict sign or abstains. It terminates for every $n$, uses only rational arithmetic, and an abstention implies
$$
 |\rho_n|\le 2(5n+4)e^{4n}(4n)^{-3n}\qquad(n\ge2).
$$
In particular an abstention implies $|\rho_n|<1$ at every $n\ge2$. The [uniform 2-adic gap theorem](two-adic-zeros.md) gives **$O(\log N)$ abstentions** for $J=4n$ through $N$. Using $J=4n^2$ reduces the bound to **$O(1+\log\log N)$**, and $J=4^n$ gives **$O(1+\log^* N)$**, where $\log^*$ counts iterated base-two logarithms down to one. All three rules terminate and certify every returned strict sign. These bounds include any actual zeros.

## The series and its tail

Write $H_j=\sum_{k=1}^j1/k$, $q_j=j^n/j!$, and let $\gamma$ be Euler's constant. For $n\ge2$,
$$
 \rho_n=\sum_{j\ge1}q_j(n/j+\gamma-H_j).
$$
Indeed the residual generating function in [the saddle manuscript](saddle-draft.md) equals
$$
 F(z)=\exp(e^z)\left[z+\gamma+\sum_{k\ge1}\frac{(-1)^k e^{kz}}{k\,k!}\right].
$$
This follows by integrating the exponential series and using the power series for $E_1(1)$. The series converge absolutely locally uniformly. In the product, the coefficient of $e^{jz}/j!$ is $z+\gamma-H_j$ because $\sum_{k=1}^j(-1)^k\binom jk/k=-H_j$, as follows by integrating $((1-t)^j-1)/t$ on $[0,1]$. Take $n$ derivatives at zero. The term $j=0$ contributes only at orders zero and one. [NIST DLMF, equation 6.6.2](https://dlmf.nist.gov/6.6.E2).

Fix $J=4n$, $Q=\sum_{j=1}^J q_j$, and $T=(n+J+3)q_J$. For every $j\ge J$,
$$
 q_{j+1}/q_j=(1+1/j)^n/(j+1)\le e^{1/4}/(4n+1)<1/2.
$$
Since $0<\gamma<1$ and $H_j\le j$, the absolute tail is at most
$q_J\sum_{k\ge1}2^{-k}(n+J+k+1)=T$.

## The fixed rule

The initial scalar signs are negative at zero and positive at one, from $0<\delta<1$. The printed triangle has a negative first row. At $n\ge2$ take the least positive $P$ with $2^P\ge48J!$. Use the explicit rational $g$ below with $|g-\gamma|\le2^{-P}$, and form
$$
 S=\sum_{j=1}^J q_j(n/j+g-H_j),\qquad E=T+2^{-P}Q.
$$
Return $+$ if $S>E$, return $-$ if $S<-E$, and abstain otherwise.

The enclosure $|\rho_n-S|\le E$ proves both strict signs. If the rule abstains then $|\rho_n|\le2E$. Since $Q<3J^n$, we have $E\le (5n+4)q_J$. The inequalities
$$
 q_J\le\frac1{(2n)!\,n^n},\qquad q_J\le e^{4n}(4n)^{-3n}
$$
follow respectively from $(4n)!\ge(2n)!(2n)^{2n}$ and $J!\ge(J/e)^J$. Thus $2E\le(10n+8)/(24n^2)<1$ for every $n\ge2$, as well as the stronger bound in the opening display.

## A rational enclosure for Euler's constant

Let $m=2^h$ be the least power of two at least $P$. With the usual Bernoulli numbers $B_k$ defined by $t/(e^t-1)$ as an exponential generating function, set
$$
 L_P=2\sum_{i=0}^{P-1}\frac{1}{(2i+1)3^{2i+1}},\qquad
 g=H_m-hL_P-\frac1{2m}+\sum_{r=1}^{P-1}\frac{B_{2r}}{2r\,m^{2r}}.
$$
The power series of $2\operatorname{arctanh}(1/3)=\log2$ gives $0<\log2-L_P\le(3/4)9^{-P}$. In the formula for $g$ with $hL_P$ replaced by $\log m$, the positive-real digamma remainder is bounded by the first omitted term. Since $\zeta(2P)<2$, its magnitude is at most
$$
 \frac{|B_{2P}|}{2P m^{2P}}
 \le \frac{4(2P-1)!}{(2\pi m)^{2P}}
 \le \frac2P\pi^{-2P}.
$$
Here $m\ge P$ and $(2P-1)!\le(2P)^{2P-1}$. Using $h\le P$ gives $|g-\gamma|\le(P+2)9^{-P}\le2^{-P}$. All truncations in this rule are fixed by $n$, with $P=O(n\log n)$ and $m<2P$. [NIST DLMF, digamma expansion and remainder](https://dlmf.nist.gov/5.11#ii) and [even zeta values](https://dlmf.nist.gov/25.6.E2).

## Uniform counts of unresolved rows

For any of the three cutoffs $J\ge4n$, define
$$
 U_n=2(n+J+4)J^n/J!.
$$
Every abstention has $|\rho_n|\le U_n$ by the same tail and rounding estimates. For two abstentions $n,m$, the integer
$$
 A_n B_m-A_m B_n=\rho_n B_m-\rho_m B_n
$$
has absolute value at most $U_n B_m+U_m B_n$. A bound strictly below one forces both rows to have the same rational $A_n/B_n=A_m/B_m$. We use $B_n\le n^n$, since a partition is determined by the map taking each element to the least member of its block.

Fix an integer $M\ge64$. For $J=4n$, the previously displayed factorial bound gives $U_n\le n^{-3n}$ for $n\ge64$. Indeed $e^4/64<9/10$ and $(10n+8)(9/10)^n<1$ at $64$ and decreases thereafter. For $M\le n,m\le2M$ the integer bound is at most $2M^{-3M}(2M)^{2M}=2(4/M)^M<1$.

For the other cutoffs, $J!\ge(J/e)^J$, $n\le J/4$, $e\le J^{1/4}$, and $2(n+J+4)\le3J\le J^{J/6}$ give $U_n\le J^{-J/3}$ for $n\ge64$. With $J=4n^2$ this is at most $M^{-(8/3)M^2}$ for $n\ge M$, while $B_m\le M^{2M^2}$ for $m\le M^2$. With $J=4^n$, we have $U_n\le2^{-(2M/3)4^M}$ for $n\ge M$ and $B_m\le2^{M2^M}$ for $m\le2^M$. In both cases twice the product of the displayed bounds is less than one.

Thus all abstentions have one common rational slope on each of the respective intervals $[M,2M]$, $[M,M^2]$, $[M,2^M]$. The [uniform 2-adic theorem](two-adic-zeros.md) gives at most six equality indices for **any** rational slope on $[M,2^M]$ when $M\ge64$. In particular each of the three blocks has at most six abstentions, including all zeros. Starting at 64 and iterating the respective right-endpoint map covers the integers through $N$ in $O(1+\log N)$, $O(1+\log\log N)$, or $O(1+\log^*N)$ blocks. There are at most 63 positive indices below 64. The constants in these counts are absolute.

## Eventual exactness under an arithmetic hypothesis

An infinite sequence of nonzero abstentions for the fixed $J=4n$ rule would force $\delta$ to be irrational with irrationality exponent at least four. Indeed the preceding bound gives $|\delta-A_n/B_n|<B_n^{-4}$ eventually since $e^4<4^3$. A rational $\delta=a/b$ instead has $|\rho_n|\ge1/b$ on every nonzero residual.

For the quadratic rule, take $J=4n^2$ and use the same formulas for $P,Q,S,E$ and $T=(n+J+3)q_J$. Predict zero on an abstention. This rule gives **every sufficiently late scalar sign whenever $\delta$ is not a Liouville number**, including if $\delta$ is rational. In fact every abstention satisfies $|\rho_n|\le 2(n+J+4)J^n/J!$, which is smaller than $n^{-Kn}$ eventually for each fixed $K>0$. If $\delta$ is rational, all sufficiently late abstentions are therefore genuine zeros. For irrational $\delta$, infinitely many abstentions would give $0<|\delta-A_n/B_n|<B_n^{-K}$ infinitely often for every $K$. Reducing the fractions preserves each inequality, and the reduced denominators are unbounded because the fractions converge to an irrational limit. This is the defining approximation property of a Liouville number. The argument concerns the finite series rule. The eventual exactness of the first corrected Lambert $W$ prediction still requires control of its crossing intervals on the integer grid.

The [exact rational implementation](experiments/rational_scalar.py) prints `?` for an abstention under each cutoff, so certified signs remain distinguishable from provisional zeros. For example, `python3 research/experiments/rational_scalar.py 2 7 16` returns $-,+,+$. It starts at $4n$ by default. The `--quadratic` and `--exponential` options advance to the larger cutoffs only after an abstention. An earlier strict certificate is valid, so this staged evaluation can only decrease the number of abstentions. Actually reaching the exponential cutoff requires $4^n$ terms and is practical only at very small indices.

## A certificate beyond the stored rows

The [MPFI implementation](experiments/certify_scalar.py) uses the same series with outward-rounded arithmetic and an adaptive cutoff. Run it from the repository root with

```sh
python3 research/experiments/certify_scalar.py 18348
```

It certifies $\rho_{18348}>0$ after 4,300 terms at 8,823 bits. At this index the leading Gaussian sign is negative and the first corrected sign is positive. This individual certificate and the rational finite rule above leave the eventual exactness of that first correction open.
