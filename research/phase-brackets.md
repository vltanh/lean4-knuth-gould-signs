# Which side of each Lambert W crossing contains the true crossing?

Let $S_p(x)=1+\sum_{k=1}^p C_k(s)/x^k$ be the finite Gaussian moment sum for $s=W_1(x)=a+ib$. Put $\Phi_p=\Phi-\arg S_p$, taking the branch with $\arg S_p\to0$, and let $\eta_{p,j}$ solve $\Phi_p(\eta_{p,j})=j\pi$. The true crossing $x_j$ solves $\Psi(x_j)=j\pi$. These increasing phases and inverse functions are defined for sufficiently large arguments. The model functions require only $W_1$, elementary operations and finite Gaussian moments. [Definitions and fixed-order remainder](sparse-crossings.md).

For all sufficiently large $j$,
$$
 \eta_{1,j}<\eta_{2,j}<x_j<\eta_{3,j}<\eta_{0,j}.
$$
The first corrected sign is wrong at every integer in $[\eta_{1,j},\eta_{2,j}]$. It is right outside the union of the half-open intervals $[\eta_{1,j},\eta_{3,j})$. Thus a decision about the first correction can require additional information only in $(\eta_{2,j},\eta_{3,j})$, of width asymptotic to $139/(2160j^3)$. A difference between the first and second corrected signs at a sufficiently late row certifies that the first is wrong. Agreement between the first and third corrected signs certifies that the first is right. Both tests evaluate the model phases at the given integer. The full first-correction discrepancy interval has width asymptotic to $1/(36j^2)$. [First-correction crossing theorem](corrected-crossings.md).

## Displacement at every fixed order

For every fixed integer $k\ge1$, the first omitted coefficient determines a signed displacement
$$
 \lim_{j\to\infty} j^k(x_j-\eta_{k-1,j})=2^k k\,c_k,
$$
where $c_k$ is the coefficient of $m^{-k}$ in the large-positive-$m$ expansion of the reciprocal scaled gamma function. All these constants are nonzero.

| Correction order $p$ | $k=p+1$ | $c_k$ | $\lim j^k(x_j-\eta_{p,j})$ |
| ---: | ---: | ---: | ---: |
| 0 | 1 | $-1/12$ | $-1/6$ |
| 1 | 2 | $1/288$ | $1/36$ |
| 2 | 3 | $139/51840$ | $139/2160$ |
| 3 | 4 | $-571/2488320$ | $-571/38880$ |

To identify $c_k$, each term of $C_k(s)$ in the Gaussian moment expansion comes from angular derivatives of orders $m_1,\ldots,m_l\ge3$, with $\sum_i m_i=2q$ and $q-l=k$. Each derivative supplies $i^{m_i}xP_{m_i}(s)$, where $P_m$ is monic of degree $m-1$. The paired Gaussian moment supplies $(2q-1)!!/[x(1+s)]^q$. Consequently $C_k$ is rational with real coefficients, and the coefficient of $s^k$ is the finite sum obtained by replacing every $P_{m_i}(s)$ and $1+s$ by its leading monomial and removing the common $s^k$. All numerical Taylor factors and Gaussian pairings are preserved.

This last sum is precisely the $k$th normalized Gaussian correction to the following elementary integral at $t=0$, for positive integers $m$:
$$
 I(m)=\frac{\sqrt{2\pi m}}{2\pi}\int_{-\pi}^\pi
    \exp\bigl(m(e^{it}-1-it)\bigr)\,dt
 =\sqrt{2\pi m}\,e^{-m}\frac{m^m}{m!}.
$$
Indeed its derivatives of orders $h\ge2$ in the exponent are $m i^h$ at zero, and the variance is $1/m$. They give exactly the numerical contractions just described. The normalized leading Gaussian is one. The integral identity follows by extracting the $m$th Fourier coefficient of $\exp(me^{it})$. The expansion is valid to each fixed order: take $|t|\le (\log m)/\sqrt m$, use Taylor expansion against the Gaussian, and bound the rest by $\exp(-c\log^2 m)$ after normalization, since $1-\cos t\ge 2t^2/\pi^2$ for $|t|\le\pi$. Uniqueness of the asymptotic coefficients now identifies the leading coefficients of the $C_k$ with those of $I(m)=1/\Gamma^*(m)$.

The reciprocal Stirling expansion has $\operatorname{sign}c_{2h-1}=(-1)^h$ and $\operatorname{sign}c_{2h}=(-1)^{h+1}$ for $h\ge1$. Nemes gives both coefficients as signed integrals of nonnegative functions. Their integrands have a strictly positive factor on a tail: $\Gamma^*(it)=1-i/(12t)+O(t^{-2})$ as $t\to+\infty$. This proves strictness for all orders. [G. Nemes, *Error bounds and exponential improvements for the asymptotic expansions of the gamma function and its reciprocal*, Theorem 1.1, equations (2.3)–(2.4), and Lemma 2.1](https://arxiv.org/abs/1310.0166).

It remains to transfer the coefficients to the roots. With $r=|s|$ and $p=k-1$, division of the fixed-order expansion by $S_p=1+O_k(r/x)$ gives
$$
 \Psi-\Phi_p=-\frac{\operatorname{Im}C_k(s)}{x^k}
              +O_k((r/x)^{k+1}).
$$
Indeed $Z/(TS_p)=1+C_k(s)/x^k+O_k((r/x)^{k+1})$, and the quadratic remainder when taking its logarithm is covered by the displayed error for every $k\ge1$. Write $C_k(s)=c_k s^k+R(s)$, where the polynomial part of the real rational function $R$ has degree at most $k-1$ and its proper fraction is $O_k(1/s)$. As $b\to2\pi$, this gives
$$
 \operatorname{Im} C_k(a+ib)=k c_k a^{k-1}b+O_k(a^{k-2}).
$$
For $k=1$ the constant polynomial part of $R$ is real. For all $k$, the contour error is $o(a^{k-1}/x^k)$ since $r\sim a\sim\log x$. At $x=\eta_{p,j}$ this determines the signed deficit $j\pi-\Psi(x)$. It tends to zero faster than $1/\log x$. The bound $\Psi'(u)\sim2\pi/\log u$ first locates the true crossing in $[x-1,x+1]$, then the mean value theorem gives
$$
 x_j-\eta_{p,j}\sim k c_k (a/x)^k.
$$
Since $j\sim 2x/a$, the claimed limit follows. Distinct powers of $1/j$ and the signs in the table give the strict ordering displayed above.

## A test using model phases alone

For any fixed even $p\ge2$, the signs of $c_{p+1}$ and $c_{p+2}$ are opposite. Let $L_j$ and $U_j$ be the lesser and greater of $\eta_{p,j},\eta_{p+1,j}$. Then for all sufficiently large $j$,
$$
 \eta_{1,j}<L_j<x_j<U_j,\qquad U_j-L_j\sim
   \frac{2^{p+1}(p+1)|c_{p+1}|}{j^{p+1}}.
$$
Each endpoint is an inverse of a finite model phase. With $m_j=\lceil\eta_{1,j}\rceil$, the following tests cover every case except the strict interval between them.

- If $m_j\le L_j$, row $m_j$ is a certified first-correction discrepancy.
- If $m_j\ge U_j$, no integer at this crossing gives a first-correction discrepancy.
- If $L_j<m_j<U_j$, the comparisons leave this crossing undecided.

To justify the endpoints, the exact discrepancy interval is the closed $[\eta_{1,j},x_j]$. An integer at $\eta_{1,j}$ gives a zero prediction and a nonzero true sign. One at $x_j$ gives a nonzero prediction and zero true value. At $L_j$ the true crossing is still ahead and the first predicted crossing has already passed; at $U_j$ both crossings have passed. Distinct triples of crossings are separated by gaps tending to infinity. The tests can alternatively be made by evaluating the monotonically increasing phases at $m_j$ and comparing them with $j\pi$. Their asymptotic starting index can depend on $p$.

For any fixed finite list of even orders $p=2,4,\ldots,2d$, the intervals $(L_j,U_j)$ are eventually strictly nested, by the displacement formula at their endpoints. In particular the test can leave a gap of any prescribed inverse-power order. An integer can be arbitrarily close to the **lower** endpoint $\eta_{1,j}$ of the original discrepancy interval even when the gap around its upper endpoint has been narrowed. Finiteness of actual errors requires deciding whether integers enter those intervals on Knuth's original grid infinitely often.

## Effective direct tests for every integer with $\log n\ge1000$

Use the branches $\Phi_p=\Phi-\arg S_p$ and $\Psi=\Phi-\arg(Z/T)$ with the small principal arguments. At every such integer,
$$
 \Phi_3(n)<\Psi(n)<\Phi_2(n)<\Phi_1(n),\qquad
 \Phi_1(n)-\Phi_3(n)<\pi/4.
$$
Consequently differing signs of $\sin\Phi_1(n)$ and $\sin\Phi_2(n)$ certify a first-correction error. Equal signs of $\sin\Phi_1(n)$ and $\sin\Phi_3(n)$ certify its correctness. These tests use trivalent signs including zero and need no additional unspecified starting row.

Here are the coefficient bounds used in the proof. Put $w=1+s=A+ib$. In the table the polynomial part of $C_k$ is displayed by its integer numerator coefficients in descending powers of $w$ and its common denominator. The final column is the largest absolute coefficient of its remaining negative powers.

| $k$ | Numerator coefficients | Denominator | Maximum proper coefficient |
| ---: | --- | ---: | ---: |
| 1 | $-2,-1$ | 24 | $7/24$ |
| 2 | $4,-44,53$ | 1152 | $455/576$ |
| 3 | $1112,-636,-10314,12163$ | 414720 | $17017/4608$ |
| 4 | $-9136,503584,-1364840,780504,50341$ | 39813120 | $126419293/3981312$ |

For reproduction by finite polynomial arithmetic, take $P_1=1$, $P_{l+1}=(1+s)P_l+sP_l'$. With an indeterminate $t$, put $Q_0(t)=1$ and
$$
 Q_m(t)=\frac1m\sum_{l=1}^m
  \frac{l P_{l+2}(s)}{(l+2)!}t^{l+2}Q_{m-l}(t).
$$
This is the coefficient recursion for an exponential series before inserting the powers of $i$. Compute $Q_1,\ldots,Q_8$. In $Q_{2k}$ replace $t^{2q}$ by $(-1)^q(2q-1)!!/w^q$ and substitute $s=w-1$. This yields the table. Indeed the total weight $2k$ specifies order $n^{-k}$ and the total moment degree $2q$ supplies $i^{2q}=(-1)^q$.

Write $u=\log n$. The [effective contour estimate](effective-phase.md) supplies $r\le2u$, $b\in[5\pi/3,2\pi]$, and
$$
 Z/T=S_k+R_k,\qquad |R_k|\le n^{-k-1/2}\quad (k=2,3,4).
$$
In particular $A=1+u-\log r\ge990$, $5<b<7$, and $|w|\le3u$. The geometric series bounds the entire proper part of $C_k$ by $M_k/(A-1)$, where $M_k$ is the table's last column. Since $\operatorname{Im}w^2=2Ab$, $2A^2b<\operatorname{Im}w^3\le3A^2b$ and $\operatorname{Im}w^4>3A^3b$ in this range, the table gives
$$
\begin{aligned}
 \operatorname{Im}C_2&\ge b(8A-44)/1152-1/(A-1)>1,\\
 \operatorname{Im}C_3&\ge b(2224A^2-1272A-10314)/414720-4/(A-1)>1,\\
 -\operatorname{Im}C_4&\ge b(27408A^3-1510752A^2-780504)/39813120-32/(A-1)>1.
\end{aligned}
$$
In the last line the omitted quadratic term contributes positively. These inequalities are uniform, using $A\ge990$.

For any $1\le k\le4$, all Laurent coefficients in the table's calculation have magnitude at most 32. Thus $|C_k|\le64|w|^k$. For every $0\le l\le4$ it follows that
$$
 |S_l-1|\le128|w|/n<1/100,\qquad
 |C_k|\,|S_l-1|\le8192(3u)^5e^{-u}<1/100.
$$
The last function decreases for $u\ge1000$. The bound on $R_4$ also yields $|Z/T-1|<1/50$. All multipliers consequently have arguments in $(-\pi/8,\pi/8)$.

For $k=3,4$ the difference between
$$
 n^k\operatorname{Im}\bigl((Z/T)\overline{S_{k-1}}\bigr)
 \quad\text{and}\quad \operatorname{Im}C_k
$$
has absolute value at most $|C_k|\,|S_{k-1}-1|+2/\sqrt n<1$. This follows by inserting $Z/T=S_{k-1}+C_k/n^k+R_k$. For $k=2$ use $S_2$ in place of $Z/T$; the remainder then vanishes. Therefore $\arg S_3>\arg(Z/T)>\arg S_2>\arg S_1$, with total spread less than $\pi/4$. Subtracting from $\Phi$ gives the asserted phase ordering. There is at most one multiple of $\pi$ between the extreme phases. A zero of the first or the second modeled sine counts as a disagreement and places the true phase strictly below that zero. A zero of the true sine places the extreme phases on opposite sides. This proves the direct sign tests with ties.
