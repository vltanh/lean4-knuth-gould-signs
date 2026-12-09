# Exponential gaps between exact Bell–Gould ratios

Let $B_n$ and $A_n$ be the Bell and Gould sequences in the [saddle manuscript](saddle-draft.md), with $B_0=1$ and $A_0=0$. For every fixed rational $c$, let $Z_c(N)$ count the indices $1\le n\le N$ with $A_n=cB_n$. Then
$$
Z_c(N)=O(1+\log^* N),
$$
where $\log^* N$ counts the base-two logarithms required to reach a number at most one. More precisely, apart from finitely many indices, the equality indices belong to finitely many sets such that successive indices $n<n'$ in each set satisfy $n'\ge 2^{a n}$ for some constant $a>0$. The uniform analysis below gives at most six occurrences of any one rational slope on every interval $[t,2^t]$ with $t\ge64$.

In particular the exact zeros of Knuth's residual $A_n-\delta B_n$ have count $O(1+\log^* N)$. If $\delta$ is irrational, the count is identically zero because $B_n$ is a positive integer. If $\delta$ is rational, the theorem applies with $c=\delta$. Finiteness of the entire zero set remains open. This argument concerns exact equality and gives no count of nonzero residuals with the wrong predicted sign.

## A factorial identity in the 2-adic numbers

Write $v_2(2)=1$ and $|y|_2=2^{-v_2(y)}$. The series $q=\sum_{l\ge0}(-1)^ll!$ converges in $\mathbb Z_2$. We claim the identity in $\mathbb Q_2$
$$
A_n-qB_n=-\sum_{l\ge0}(-1)^l l!(-1-l)^n.
$$
To check it, put $u=e^z-1$ in the exponential generating functions. The Bell series becomes $e^u$. The Gould series $A$ satisfies $dA/du-A=1/(1+u)$ and $A(0)=0$. If $A=\sum a_k u^k/k!$, then $a_{k+1}-a_k=(-1)^k k!$, so $a_k=\sum_{l<k}(-1)^l l!$. Substitution back into $u=e^z-1$ gives $A_n=\sum_{k\le n} S(n,k)a_k$ and $B_n=\sum_{k\le n} S(n,k)$, where $S(n,k)$ are the Stirling numbers of the second kind. On a falling factorial $(y)_k=y(y-1)\cdots(y-k+1)$ the sum on the right gives
$$
-\sum_{l\ge0}(-1)^l l!(-1-l)_k
=-\sum_{v\ge k}(-1)^v v!=a_k-q.
$$
Expanding $y^n=\sum_{k\le n}S(n,k)(y)_k$ proves the factorial identity, including $k=0$ under the empty-product convention.

Set $j=l+1$. The portion of the right-hand side supported on even $j$ is
$$
T_n=\sum_{j\ge2,\ j\ \text{ even}}(j-1)!(-j)^n,\qquad v_2(T_n)=n\quad(n\ge1).
$$
The $j=2$ term has valuation exactly $n$. Every other even $j$ gives valuation at least $n+1$ because $(j-1)!$ is even.

## Analytic interpolation of the Bell numbers

For $0\le \ell<12$, the values $B_{\ell+12k}$ at $k=0,1,\ldots$ extend to a restricted power series in $k$ over $\mathbb Q_2$. A restricted power series has coefficients tending to zero and converges throughout the closed unit disk.

Here is a direct operator proof. Use power series in $u=t-1$ with norm $\|\sum b_m u^m\|=\sup_m |b_m|_2 r^m$, requiring $|b_m|_2r^m\to0$, with $r=2^{-1/4}$. This is a complete normed algebra over $\mathbb Q_2$. Write $\partial=d/dt$. Then $\|t\|=1$, $\|\partial\|\le r^{-1}$, and $\|\partial^2\|\le 2^{-1}r^{-2}$ since $m(m-1)$ is even. Put $D=t(\partial+1)$. The identity $B_n=(D^n1)(1)$ follows by differentiating $\exp(e^z-1)$ with $t=e^z$.

The operator $S=D^2-D-I$ satisfies
$$
S=(t^2-1)+t^2(2\partial+\partial^2),\qquad \|S\|\le 2^{-1/2}.
$$
Indeed $t^2-1=2u+u^2$ and $2^{-1}r^{-2}=r^2=2^{-1/2}$. In the equivalent norm $\|f\|_*=\max(\|f\|,\|Df\|)$ the same bound for $S$ holds because $S$ and $D$ commute. Also $\|D\|_*\le1$ since $D^2f=Df+f+Sf$. The polynomial identity
$$
D^3-I=2D+(I+D)S
$$
therefore has right-hand side of norm at most $2^{-1/2}$. If $\|U\|_*\le 2^{-b}$, squaring $I+U$ gives a difference from $I$ of norm at most $2^{-\min(1+b,2b)}$. Applying this twice yields $\|V\|_*\le1/4$ for $V=D^{12}-I$.

In a new variable $k$, the polynomial $\binom{k}{h}$ has Gauss norm at most $2^{v_2(h!)}\le2^h$ on the unit disk. Consequently the operator-valued series $\sum_{h\ge0}\binom{k}{h}V^h$ converges there as a restricted power series: its terms have Gauss norms at most $2^{-h}$. At nonnegative integer $k$ it equals $(I+V)^k$. Applying the series to $1$, then applying $D^\ell$ and evaluating at $t=1$, yields the asserted interpolation of $B_{\ell+12k}$.

## Zeros of an analytic function on each residue class

For odd $j$, the integer $(-j)^{12}-1$ is divisible by $16$. The same binomial expansion with $V=(-j)^{12}-1$ extends $(-j)^{\ell+12k}$ to a restricted power series in $k$ of Gauss norm at most one. Multiplication by $(j-1)!$ and summation over odd $j$ therefore converge in the restricted-power-series algebra, since $v_2((j-1)!)\to\infty$.

For fixed rational $c$, combine this odd part of the factorial identity with $(q-c)B_{\ell+12k}$. The result is a restricted analytic function $H_\ell(k)$ over $\mathbb Q_2$ such that for integer $n=\ell+12k\ge1$,
$$
A_n-cB_n=H_\ell(k)+T_n.
$$
Allowing an even denominator for $c$ only multiplies the norm of one summand by a fixed factor. An equality $A_n=cB_n$ forces $v_2(H_\ell(k))=n$. When $H_\ell$ vanishes identically, the even tail $T_n$ excludes every equality in that class.

For a nonzero $H_\ell$, Strassmann's theorem gives finitely many roots $\alpha$ in $\mathbb Z_2$. Take disjoint neighborhoods of the roots. Near a root of multiplicity $m$, the analytic factorization $H_\ell(k)=(k-\alpha)^m U(k)$ has $v_2(U(k))=b$ constant on a sufficiently small neighborhood, since $U(\alpha)\ne0$. On the compact complement of those neighborhoods $v_2(H_\ell)$ is bounded above. Thus every sufficiently large equality index in the class can be assigned a root with
$$
v_2(k-\alpha)=(n-b)/m.
$$
Here the zeros of $H_\ell$ themselves cannot be equality indices because $T_n\ne0$. The finite-zero theorem for restricted power series is stated in [Keith Conrad, *Strassmann's Theorem and an Application*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/strassmannapplication.pdf).

For two equality indices $n<n'$ assigned to the same root, the ultrametric inequality gives $v_2(k'-k)\ge(n-b)/m$. Since $k'-k$ is a positive integer, $n'-n=12(k'-k)\ge 2^{(n-b)/m}$. In particular $n'\ge2^{a n}$ for all sufficiently large $n$, with $a=1/(2m)$. Two successive applications of $x\mapsto2^{a x}$ eventually give at least $2^x$. It follows that each root accounts for $O(1+\log^*N)$ equality indices through $N$. Summing over twelve residue classes and their finitely many roots proves the theorem.

If infinitely many equalities occur, at least one root $\alpha\in\mathbb Z_2$ must therefore have infinitely many distinct nonnegative integer approximants $k$ with $|k-\alpha|_2\le 2^{-a'k}$ for some $a'>0$. Such a root is a 2-adic Liouville number. To check transcendence directly, suppose $P(\alpha)=0$ for a nonzero integer polynomial $P$ of degree $d$. Dividing $P(X)$ by $X-\alpha$ gives coefficients in $\mathbb Z_2$, so $v_2(P(k))\ge v_2(k-\alpha)$. For sufficiently large positive $k$, the nonzero integer $P(k)$ also satisfies $v_2(P(k))\le\log_2|P(k)|\le d\log_2 k+O_P(1)$. This excludes the required approximations. Thus a proof that the finitely many analytic roots have finite integer-approximation exponents would imply finiteness of exact equalities for that slope.

## A uniform bound over all rational slopes

Every fixed rational $c$ occurs as $A_n/B_n$ **at most six times in $[t,2^t]$ for every real $t\ge64$**. In particular the implied constant in $Z_c(N)=O(1+\log^* N)$ is absolute. The local statement also permits a different fixed slope in each interval of a tower partition.

Write $c=a/b$ in lowest terms with $b>0$. In each residue class use the translated coordinate $n=\ell+12+12K$. Let $U_\ell(K)$ and $V_\ell(K)$ interpolate $A_n-T_n$ and $B_n$. Translation by one in the previous binomial expansions preserves their construction: use $D^{\ell+12}$ in the Bell series and $(-j)^{\ell+12}$ in the odd-atom series. Both have Gauss norm at most one, as does the factorial sum $q$. Put
$$
 H=bU_\ell-aV_\ell.
$$
At an equality index $v_2(H(K))=n+v_2(b)\ge n$. This also handles an even denominator.

We first establish the uniform normalization $2^{-5}\le\|H\|\le1$. At $K=0,1$ compute
$$
 U_\ell(0)V_\ell(1)-U_\ell(1)V_\ell(0)\pmod {64}.
$$
Since these indices are at least 12, both even tails vanish modulo 64. In order $\ell=0,\ldots,11$, the residues are
$$
28,60,24,36,20,40,4,60,32,28,52,48.
$$
Their valuations are all at most five. The two sampled columns are therefore linearly independent over $\mathbb Q_2$. If both $H(0)$ and $H(1)$ had valuation exceeding the determinant valuation, the adjugate identity would force both $a$ and $b$ to be even. This proves the norm bound.

For the degree calculation, the $h$-th Newton term in either interpolant has Gauss norm at most $2^{-2h+v_2(h!)}$. For the Bell part use $\|D^{12}-I\|_*\le1/4$ and $\|1\|_*=1$. For the odd part the scalar $(-j)^{12}-1$ has norm at most $1/16$, and the factorial weights are integral. The same estimate holds for $H$. For $h\ge5$ it is at most $2^{-6}$ since $v_2(h!)\le h-1$. Therefore the first five Newton terms give **all** monomial coefficients of each interpolant modulo 64. The degree $m$ of the last coefficient attaining $\|H\|=2^{-e}$, called the Weierstrass degree, and the integer $e\le5$ are completely determined by these residues.

The finite calculation uses the five samples $n=\ell+12+12K$ for $0\le K\le4$. Standard forward differences give the coefficient of $\binom Kh$ for $h\le4$. Computing with $A_n$ in place of $U_\ell(K)$ at these samples changes the values by multiples of $2^{12}$. Converting the first five Newton terms to monomials divides by at most $4!$, losing at most three powers of two. Thus the resulting coefficients modulo 64 are exact. The Bell and Gould inputs follow from $B_{n+1}=\sum_i\binom ni B_i$ and $A_{n+1}=\mathbf1_{n=0}+\sum_i\binom ni A_i$.

If $a$ is even, $b$ is odd and $H$ has odd constant coefficient and even nonconstant coefficients in every class. It has degree zero throughout. If $a$ is odd, divide by this unit and consider $H/a=(b/a)U_\ell-V_\ell$. There are 64 possible residues for $b/a$. The individual degrees are at most two. For the sum of the twelve degrees the frequencies are as follows.

| Sum of degrees | 0 | 1 | 2 | 3 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Number of slope residues | 12 | 16 | 16 | 4 | 16 |

For each $H$, one-variable Weierstrass preparation gives a monic polynomial of degree $m$ with coefficients in $\mathbb Z_2$ times a unit of Gauss norm $2^{-e}$. Such a unit has constant absolute value on the closed unit disk, since its constant coefficient strictly dominates all the others. The polynomial roots $\alpha_1,\ldots,\alpha_m$ in $\mathbb C_2$, counted with multiplicity, all belong to that disk. Consequently
$$
 v_2(H(K))=e+\sum_{i=1}^m v_2(K-\alpha_i).
$$
Here $v_2$ denotes its extension to $\mathbb C_2$. For $m=0$, equality is impossible when $n\ge64$. For $m>0$, assign each hit to a root with $v_2(K-\alpha_i)\ge(n-e)/m$. Two hits $n<n'$ assigned to that root then satisfy
$$
 n'-n\ge 12\cdot 2^{(n-e)/m}.
$$
The preparation and norm statements follow from the [one-variable Weierstrass preparation theorem, Corollary 15.10](https://adrien.morin.perso.math.cnrs.fr/img/course_notes/bmstnotes.pdf#page=59).

Each root accounts for at most two hits in $[t,2^t]$ when $t\ge64$. Indeed $m\le2$ and $e\le5$. Starting from $n\ge t$, a second hit has $n'\ge12\cdot2^{(t-5)/2}>2t+5$, so a third would exceed $2^t$. A degree-one class with $e\le3$ contributes at most one hit, since its first gap is at least $12\cdot2^{t-3}>2^t$. For each slope residue add one for each such class and $2m$ for every other class. The resulting upper bounds and their frequencies are

| Upper bound on hits | 0 | 1 | 2 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Number of slope residues | 12 | 12 | 20 | 4 | 16 |

Thus six suffices uniformly over all rational slopes. Iterating $t\mapsto2^t$ from 64 and counting the initial indices proves the absolute iterated-logarithm bound. All determinants, degrees, and block bounds can be reproduced with standard Python. [Finite verifier](experiments/verify_ratio_gaps.py)
