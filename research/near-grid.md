# One-sided near crossings on the original integer grid

There are infinitely many printed rows of each strict sign at which the first corrected score is small and the integer falls *after* its predicted crossing. Write $F(t)=\Phi_1^{-1}(\pi t)$, $\eta_j=F(j)$ and $d_j=\lceil\eta_j\rceil-\eta_j$. For each parity of $j$, infinitely many $j$ satisfy
$$
 d_j\asymp j^{-1/2},\qquad
 0<\Phi_1(n_j)-j\pi\asymp (n_j\log n_j)^{-1/2},\quad n_j=\lceil\eta_j\rceil .
$$
The first corrected prediction is correct at every sufficiently late one of these rows. The [crossing proof](corrected-crossings.md) places a discrepancy exactly in the closed interval $[\eta_j,x_j]$ of width asymptotic to $1/(36j^2)$. The distances constructed here are larger than that width.

## Proof on integer rows

The [smooth inverse calculation](sparse-crossings.md#the-shape-of-a-fixed-order-crossing-curve) gives $F'(t)\sim (\log t)/2$ and $F''(t)\sim1/(2t)$, the latter by differentiating the scaled, sheared curves twice at 1. Thus for each sufficiently large integer $m$ there is a unique sufficiently large $t=t_m$ with $F'(t)=m$. Put $g(v)=F(v)-mv$. Uniformly for $0<y\le 6\sqrt t+1$,
$$
 g'(t+y)=\int_t^{t+y}F''(w)\,dw=(1+o(1))y/(2t).
$$
On $I=[t+3\sqrt t,t+6\sqrt t]$ the variation of $g$ is therefore $27/4+o(1)$. Each increment over a unit subinterval of $I$ lies between $c/\sqrt t$ and $C/\sqrt t$ for absolute $0<c<C$ and large $t$.

Choose an integer $q$ in $g(I)$ at distance at least one from the endpoints, and let $k$ be the ceiling of its inverse in $I$. The derivative bound ensures $k-3,\ldots,k$ all lie in $I$ for large $t$. Then $g(k-1)<q\le g(k)$. For each $j\in\{k-3,k-2\}$, the difference $q-g(j)$ lies between $c/\sqrt t$ and $3C/\sqrt t$. In particular it is strictly between zero and one. Since $m,j,q$ are integers,
$$
 n_j=mj+q=\lceil F(j)\rceil,\qquad d_j=q-g(j)\asymp j^{-1/2}.
$$
These two indices $j$ have opposite parity. The blocks are eventually disjoint: integrating the estimate for $F''$ from $t_m$ to $t_{m+1}$ gives $1=(1+o(1))\log(t_{m+1}/t_m)/2$, so $t_{m+1}/t_m\to e^2$.

Now $n_j\sim j\log j/2$ and $\Phi_1'(x)\sim2\pi/\log x$. The mean value theorem gives $\Phi_1(n_j)-j\pi\asymp (\sqrt j\log j)^{-1}\asymp(n_j\log n_j)^{-1/2}$ with positive sign. Thus $Y_1(n_j)=|S_1(n_j)|\sin\Phi_1(n_j)$ has sign $(-1)^j$ and modulus of this same order, since $|S_1|\to1$. The distance $d_j$ exceeds the true crossing displacement $x_j-\eta_j$ for large $j$. The actual residual therefore has the predicted sign on these rows. [Signed displacements at other orders](phase-brackets.md).

## Long blocks of agreement in short intervals

There are absolute constants $c,C>0$ such that, for every sufficiently large $N$ and every $C\log N\le H\le N$, the interval $[N,N+H]$ contains **at least $c\sqrt{H\log N}$ consecutive integer rows** on which the first corrected prediction agrees with the actual strict sign. Throughout the block $|Y_1(n)|\gg H/(N\log N)$. The sign can change many times inside a block of correct predictions.

In particular, for each fixed $\varepsilon>0$, every sufficiently large $[N,(1+\varepsilon)N]$ contains a block of at least $c_\varepsilon\sqrt{N\log N}$ such rows, each with $|Y_1(n)|\gg_\varepsilon1/\log N$. Take $H=\min(1,\varepsilon)N$.

Let $A=F^{-1}(N+H/4)$ and $B=F^{-1}(N+H/2)$. From $F^{-1}(x)\sim2x/\log x$, $F'(v)\sim(\log v)/2$, and $F''(v)\sim1/(2v)$ we have, uniformly for $v\in[A,B]$,
$$
 v\asymp N/\log N,\qquad F'(v)\asymp\log N,\qquad
 F''(v)\asymp (\log N)/N .
$$
All implied constants here and below are absolute. Integrating these derivative estimates gives $B-A\asymp H/\log N$ and $\Delta=F'(B)-F'(A)\asymp H/N$. Set $q=\lceil2/\Delta\rceil$, so $q\asymp N/H$ and some $m/q$ lies strictly between these slopes. Choose $t\in(A,B)$ with $F'(t)=m/q$.

Put $w=\sqrt{t/q}\asymp\sqrt{H/\log N}$ and $g(v)=qF(v)-mv$. Since $w\le\sqrt t$, the estimate $F''(t+y)=(1+o(1))/(2t)$ is uniform for $0\le y\le6w$ as $N\to\infty$, even as $H$ varies. For $I=[t+3w,t+6w]$, integration gives
$$
 g'(t+y)=(1+o(1))y/(2w^2),\qquad |g(I)|=27/4+o(1).
$$
Thus $g$ increases on $I$, with $g'\le4/w$ there, and its image contains $[k+1/4,k+3/4]$ for some integer $k$. The inverse image of this band has length at least $w/8$. Increase the absolute constant $C$ so that $w\ge32$ whenever $H\ge C\log N$. This inverse image then contains consecutive integer indices $a,\ldots,b$ with $b-a\ge w/16$. Each of them satisfies
$$
 q\operatorname{dist}(F(j),\mathbb Z)
 \ \ge\ \operatorname{dist}(qF(j),\mathbb Z)
 \ =\ \operatorname{dist}(g(j),\mathbb Z)\ \ge\ 1/4 .
$$

The exact discrepancy interval $[F(j),x_j]$ has length $O(j^{-2})$. Since $q\ll N/H\ll N/\log N\asymp j$, this length is strictly less than $1/(4q)$ for all sufficiently large $N$, uniformly over the block. Every one of these intervals therefore misses the integer grid. Earlier discrepancy intervals end at or before $x_{a-1}<F(a)$, since $F(a)-F(a-1)\sim(\log a)/2$. Later ones begin at or after $F(b+1)>F(b)$. Thus the two increasing phases give the same strict sign at every integer from $\lceil F(a)\rceil$ through $\lfloor F(b)\rfloor$, inclusive. [Exact crossing criterion](corrected-crossings.md)

These rows all lie in $[N,N+H]$. Indeed $N+H/4<F(t)<N+H/2$ and $F(t+6w)-F(t)\le K\sqrt{H\log N}$ for an absolute $K$, by the bound on $F'$ throughout this window. Choosing $C\ge4K^2$ makes the latter displacement at most $H/2$. The number of rows is at least $F(b)-F(a)-1\gg w\log N\gg\sqrt{H\log N}$. Each such integer is at least $1/(4q)$ away from every predicted crossing, including the two exterior neighbors, which are a full crossing gap away. Integrating $\Phi_1'(x)\sim2\pi/\log x$ to the neighboring crossings gives $\operatorname{dist}(\Phi_1(n),\pi\mathbb Z)\gg1/(q\log N)$. The score bound follows from $|S_1|\to1$ and $|\sin z|\ge (2/\pi)\operatorname{dist}(z,\pi\mathbb Z)$ for real $z$.

## A certified 500-bit near crossing

Let $N=2^{1500}$ and $n=N+h$, with
```text
h = 823122868814838203997863502755437487068413693309005513679569493269964926107527964605158549900188892380497315267207816432723444446154499713541632194637
```
At this original integer row, $Y_1<0$, $2^{-501}\le|Y_1|<2^{-500}$, and $\cos\Phi_1<0$. Thus $\Phi_1$ is just **above** the nearest odd multiple of $\pi$. The second-order correction moves the normalized residual toward zero. Its displacement from $Y_1$ is positive and smaller than $2^{-2994}$, compared with $|Y_1|\ge2^{-501}$. The actual residual is negative. This decisive separation uses the [effective contour bound](effective-phase.md), which encloses $\rho_n/(4\pi n!|T(n)|)$ within $n^{-5/2}$ of $Y_2(n)$.

To propose $h$ cheaply, set $\alpha=\arg W_1(N)/\pi$ and $\beta=\Phi_1(N)/\pi$. Use the last continued-fraction convergent $p/q$ of $\alpha$ whose denominator is less than $2^{501}$ (here $q$ has 500 bits). Take $h$ in $[0,q)$ congruent to $p^{-1}\operatorname{round}(-q\{\beta\})$ modulo $q$. This places the **linear** phase $\beta+h p/q$ near an integer. Only the subsequent outward-rounded calculation is used to certify the actual nonlinear phase and its side.

For a replay, run these commands in `research/experiments` on GNU/Linux with MPFI and MPFR installed.

```sh
h=823122868814838203997863502755437487068413693309005513679569493269964926107527964605158549900188892380497315267207816432723444446154499713541632194637
python3 certify_far_phase.py --pow2 1500 --offset "$h" --score-bound
python3 - "$h" <<'PY'
import ctypes
import sys
from certify_far_phase import model_values, get_exp

n = 2**1500 + int(sys.argv[1])
first, second, error, companion = model_values(n, 6000)
for label, value in [("Y1", first), ("Y2-Y1", second-first),
                     ("bound on total displacement", (second-first).unary("abs") + error)]:
    a = value.unary("abs")
    lower = get_exp(ctypes.byref(a.value.left)) - 1
    upper = get_exp(ctypes.byref(a.value.right))
    print(label, value.sign(), lower, upper)
PY
```

The last three output lines give sign and dyadic magnitude exponents: `Y1 -1 -501 -500`, `Y2-Y1 1 -2995 -2994`, and `bound on total displacement 1 -2995 -2994`. Here a pair $(l,u)$ means $2^l\le |v|<2^u$. Since $n^{-5/2}<2^{-3750}$, the positive displacement $Y_2-Y_1$ also exceeds the enclosure error. This example certifies a close approach from the side on which a failure could occur. Deciding eventual exactness still requires deciding whether infinitely many integer distances $d_j$ fall inside the much narrower actual crossing intervals.
