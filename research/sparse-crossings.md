# A Lambert W sign rule with subpolynomially many exceptions

Write $s=W_1(x)$, $r=|s|$, and let $Z,T,\Psi,\Phi$ be the contour coefficient, Gaussian model and their phases in [the saddle proof](saddle-draft.md). Thus
$$
\rho_n=4\pi n!|Z(n)|\sin\Psi(n),\qquad Z/T\longrightarrow1.
$$
On the original integer grid the following statements hold.

1. For every $\varepsilon>0$, there is a **fixed**, explicitly constructible saddle correction order whose sign disagrees with $\rho_n$ at most $O_\varepsilon(N^\varepsilon)$ times through $N$.
2. The **single** choice $p(n)=\lfloor\log\log n\rfloor$ for $n\ge3$ gives this bound for every $\varepsilon>0$ simultaneously. There is a test, specified below, that flags all sufficiently late errors and flags at most $O_\varepsilon(N^\varepsilon)$ rows.
3. If $\tau(n)\ge0$ satisfies $\tau(n)=O_A(n^{-A})$ for every $A>0$, the same bound holds for the number of indices with $|\sin\Psi(n)|\le\tau(n)$. In particular, for any fixed $K$, at most $O_{K,\varepsilon}(N^\varepsilon)$ indices through $N$ satisfy $|\rho_n|\le n^K$. This includes every exact zero.

The constants and starting indices are asymptotic. These results allow infinitely many exceptional indices. For the specific **first** correction, the sharper description of each possible failure is the [one-sided crossing theorem](corrected-crossings.md).

## Finite saddle coefficients and the growing-order remainder

Put $h=\sqrt{r/x}$, $v=\sqrt{xr}(\theta-\arg s)$, $D=1+s$. Define
$$
G(\lambda,v)=\frac{r}{s\lambda^2}
 \left(\exp\left(s(e^{i\lambda v/r}-1)\right)-1-\frac{is\lambda v}{r}\right),
\qquad G(0,v)=-Dv^2/(2r).
$$
At $\lambda=h$, this is the original saddle exponent minus its stationary value. Expand $\exp(G(\lambda,v)-G(0,v))=\sum_{m\ge0}A_m(v)\lambda^m$. Each $A_m$ is a polynomial of degree at most $3m$ and has the parity of $m$. Define $S_p(x)$ by integrating $\sum_{m=0}^{2p}h^m A_m(v)$ against $\exp(-Dv^2/(2r))$ on the real line and dividing by the Gaussian integral. This is a finite elementary calculation. Replace $v^{2k}$ by $(2k-1)!!(r/D)^k$ and odd powers by zero. In particular $S_0=1$ and $S_1=1+C_1(s)/x$.

Here are uniform bounds when $p$ grows. With $w=\lambda v$, the function $g(w)=\exp(s(e^{iw/r}-1))$ is bounded on $|w|\le1$ by an absolute constant for $r\ge1$, since $|s|=r$. Its Taylor remainder after degree two is $O(|w|^3)$ on $|w|\le1/2$, by Cauchy's estimate. As $|r/s|=1$, this proves $|G-G(0,v)|\ll |\lambda||v|^3$ there. On the circle $|\lambda|=c/(1+|v|)^3$, the exponentiated perturbation is therefore bounded independently of $x,v$. Cauchy's estimate gives
$$
|A_m(v)|\le C\,[C(1+|v|)^3]^m.
$$
On $|v|\le V=\log x$, the Taylor tail starting at $2p+1$ is $O([Ch(1+V)^3]^{2p+1})$ uniformly for large $x$. Multiplying by the Gaussian and integrating preserves this bound, since $\operatorname{Re}(D/r)\to1$ and the Gaussian integral stays bounded away from zero. For $p\le\log\log x$ the full-line moments of the retained polynomials differ from their window integrals by $O(e^{-c_1 V^2})$ uniformly. Indeed $m\log(C(1+|v|)^3)=o(v^2)$ uniformly on $|v|\ge V$, $m\le2\log\log x$, so the Gaussian absorbs every term as well as their number. The off-window contour bounds in §3 of the saddle proof give another $O(e^{-c_2 V^2})$ relative error: the local angular loss is quadratic out to a fixed small height displacement, and all other contributing arcs have loss at least a constant times $x/r^2$, up to polynomial factors.

Consequently for $p=\lfloor\log\log x\rfloor$ and all sufficiently large $x$,
$$
 |Z(x)/T(x)-S_p(x)|\le x^{-p/2}.
$$
For fixed $p$ the same argument gives $O_p((r/x)^{p+1})$: retain weights through $2p+1$, whose final odd weight integrates to zero. On the central window the Cauchy tail is bounded pointwise by $O_p(h^{2p+2}(1+|v|)^{6p+6})$ and all the required Gaussian moments are finite.

The single sign rule uses $Y_p(n)=-\operatorname{Im}(e^{-i\Phi(n)}S_p(n))$. Return its sign if $|Y_p(n)|>n^{-p/2}$, and flag the index otherwise. An accepted sign is correct at every sufficiently large index. At a flagged index $|\sin\Psi(n)|\le 3n^{-p/2}$ eventually, since $|Z/T|\to1$. Forcing a prediction on the flagged rows gives the same upper bound on the number of mistakes.

## The shape of a fixed-order crossing curve

For a fixed $p$, define $F_p(t)$ by $\Phi(F_p)-\arg S_p(F_p)=\pi t$ on the increasing branch at infinity. The finite Gaussian contractions give
$$
 S_p(x)=1+\sum_{k=1}^p C_k(s)/x^k,
$$
where $C_k$ is rational in $s$ with real coefficients and grows as $O_k(|s|^k)$ at infinity. Indeed an exponent derivative of order $m\ge3$ is $i^mxP_m(s)$ with $\deg P_m=m-1$. A product of $l$ such derivatives of total angular degree $2q$ supplies $x^{l-q}$ and a denominator $D^q$ from its Gaussian moment. Its numerator has degree at most $2q-l$, giving growth at most $q-l=k$. Odd total degrees vanish.

We give smooth control of the inverse after scaling, without differentiating the contour remainder. Write $s=a+ib$ and $w=1/a$. For $a$ large, $b=2\pi-\arctan(wb)$, so $b=B(w)$ is real analytic near $0$, with $B(0)=2\pi$. Write $r=aR(w)$ where $R(w)=\sqrt{1+w^2B(w)^2}$ and $x=r e^a$. The equation of the model crossing is
$$
 t=e^a K_p(w,e^{-a}),\qquad K_p(0,0)=2.
$$
Indeed its leading term in $K_p$ is $r(\arg s+b/r^2)/\pi$, analytic in $w$. The rest is $e^{-a}(\arg(1+s)/2-\arg S_p)/\pi$. Each $C_k(s)/r^k$ is analytic in $w$ with a real limit at zero. Thus $K_p(w,y)$ is real analytic around $(0,0)$ with $K_p(0,y)=2$ for all small real $y$. All arguments here are the continuous small branches.

Set $L=\log(t/2)$, $a=L+H$. The equation
$$
 2=e^H K_p\left(\frac{1/L}{1+H/L}, e^{-L}e^{-H}\right)
$$
has derivative 2 in $H$ at $(1/L,e^{-L},H)=(0,0,0)$. The analytic implicit function theorem gives $H=H_p(1/L,e^{-L})$ with $H_p(0,y)=0$. Substituting in $x=r e^a$ gives
$$
 F_p(t)=\frac t2\,[L+c_p+E_p(1/L,2/t)]
$$
where $E_p$ is real analytic around $(0,0)$, $E_p(0,0)=0$. In this step $H_p(q,y)$ being divisible by $q$ removes the apparent pole in $(e^{H_p}-1)/q$. Thus $F_p'(t)\sim(\log t)/2$. For $1\le u\le2$ and any fixed $k$, the normalized curves
$$
 g_J(u)=F_p(Ju)/J-\tfrac12(\log(J/2)+c_p)u
$$
converge in $C^k[1,2]$ to $g(u)=u\log u/2$. This follows directly by differentiating the analytic remainder at $(1/\log(Ju/2),2/(Ju))$. Each derivative with respect to $u$ tends uniformly to zero, as does the remainder itself.

Let $x_j$ be the actual crossing $\Psi(x_j)=j\pi$. The fixed-order phase error is $O_p((r/x)^{p+1})$. Since $\Psi'\sim2\pi/\log x$, the mean value theorem, first on a unit neighborhood of $F_p(j)$ and then up to its crossing, gives
$$
 |x_j-F_p(j)|\ll_p (\log j)j^{-p-1},\qquad x_j\sim j\log j/2.
$$
An integer $n$ whose fixed-order sign disagrees lies between the actual and modeled crossings, including their endpoints. An integer with superpolynomially small $|\sin\Psi(n)|$ is within $O_A(j^{-A})$ of an actual crossing for every $A$, by the same derivative estimate and the elementary bound on the distance of a real argument from $\pi\mathbb Z$.

## An integer determinant

Fix degree $d\ge1$, put $D_0=(d+1)(d+2)/2$, $B_0=D_0(D_0-1)/2$, and choose $p=D_0$. On $J\le j\le2J$ consider all pairs $(j,n)$ of integers with $|n-F_p(j)|\ll_p(\log J)J^{-p-1}$. There is at most one such $n$ for each large $j$. Take any $D_0$ of these pairs with distinct $j_i$. Form the square matrix of evaluations of $u^a y^b$, $a+b\le d$, at
$$
 u_i=j_i/J,\qquad y_i=n_i/J-\tfrac12(\log(J/2)+c_p)u_i.
$$
If its determinant is $\Delta$, then $J^S\Delta$ is an integer, where $S=\sum_{a+b\le d}(a+b)=d(d+1)(d+2)/3$. Indeed the full monomial basis is preserved by the real shear $y\mapsto y-cu$, whose matrix is triangular with diagonal one. Undoing the scaling recovers an integer matrix.

Uniformly over the nodes and these perturbations, there are positive constants $b_d,B_d$ for which
$$
 b_d\ \le\ \frac{|\Delta|}{\prod_{i<k}(u_k-u_i)}\ \le\ B_d
$$
at all sufficiently large $J$ for $u_1<\cdots<u_{D_0}$. To see this, first substitute the limiting curve $y=g(u)$. Grouping monomials by degree gives scalar multiples of $u^a(\log u)^b$, $0\le b\le a\le d$. After the substitution $u=e^z$ their span consists of $\sum_{a=0}^d e^{az}P_a(z)$ with $\deg P_a\le a$. A nonzero member has at most $D_0-1$ zeros counted with multiplicity. Divide by the lowest exponential present and differentiate one more time than the degree of its polynomial. This kills that polynomial and leaves every higher exponential with its polynomial degree unchanged. Induction and Rolle's theorem with multiplicities give the bound.

Replace row $i$ of the evaluation matrix by the divided difference on nodes $u_1,\ldots,u_i$ in each column, simultaneously using the original rows. The resulting determinant is $\Delta$ divided by the displayed Vandermonde product. For the limiting curve these divided differences extend continuously to repeated nodes. The determinant there stays nonzero: singularity would give a nonzero linear combination whose first $D_0$ Newton coefficients vanish, hence which vanishes at the nodes with their respective multiplicities by Hermite interpolation. Compactness of the ordered closed node simplex now bounds the limiting determinant above and away from zero. The $C^{D_0-1}$ convergence just proved gives uniform convergence of these divided differences for the model, by their simplex integral formula. Finally perturbing from $g_J(u_i)$ to $y_i$ changes each monomial value by $O_d(J^{-p-2}\log J)$, since the ordinates stay bounded. Distinct nodes are at least $1/J$ apart, so a divided difference of order $k\le D_0-1$ changes by at most $(k+1)J^k$ times this error, which tends to zero. This proves both bounds.

If all $j_i$ lie in an interval of length $c_dJ^{1-S/B_0}$, then $0<|J^S\Delta|\le B_dc_d^{B_0}<1$ for a sufficiently small fixed $c_d$. This contradicts integrality. Covering the block by such intervals shows that it contains $O_d(J^{S/B_0})$ pairs, with
$$
 \frac{S}{B_0}=\frac{8}{3(d+3)}.
$$
Choose $d$ so this exponent is at most $\varepsilon$ and sum over dyadic blocks up to $j\ll N/\log N$. This proves the fixed-order and small-sine counts. The growing-order sign rule follows from its flagging bound. Finally Stirling's formula and the explicit $T$ give $\log(n!|Z(n)|)\sim n\log n$. Hence $n^K/(4\pi n!|Z(n)|)$ is superpolynomially small, proving the last claim.

The short-interval determinant method originates in the work of Bombieri and Pila. The uniform divided-difference argument above allows near-integer ordinates and the varying family $g_J$. [Bombieri and Pila, *The Number of Integral Points on Arcs and Ovals*](https://people.maths.ox.ac.uk/pila/Ovals.pdf).
