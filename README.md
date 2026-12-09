# Knuth–Gould signs

Knuth asked for a study of the sign pattern in the Gould-number asymptotics shown in his answer to exercise 7.2.2.1–190. The results here describe the sign bands in **every** row and how long a sign persists down the first column.

Let the Gould and Bell rows start at printed row 2 with $(1,1)$ and $(2,1)$. For either triangle, start the next row at the right with the old leftmost entry, then add the old entries from right to left. Write $R_{n,k}(t)=A_{n,k}-t B_{n,k}$, with printed columns $1\le k\le n$. The critical slope is the Euler–Gompertz integral

$$
\delta=\int_0^\infty \exp(1-\exp x)\,dx
      =\int_0^\infty \frac{e^{-v}}{1+v}\,dv.
$$

The second display follows by substituting $v=e^x-1$. A strict crossing counts a change between consecutive nonzero signs after ties are deleted.

## Exact results

| Question | Answer |
| --- | --- |
| What happens at an arbitrary slope $t$? | In each row the positive and negative cells of $R(t)$ each occupy at most one circular block after ties are deleted. |
| Which slope keeps both colors in every row? | Exactly $\delta$. It lies strictly inside the ratio interval of every row. For $t\ne\delta$, every sufficiently late cell has the sign of $\delta-t$. |
| How uniformly do the ratios converge? | Every valid cell satisfies $\lvert A_{n,k}/B_{n,k}-\delta\rvert\le 1/n$. Each row computes rational upper and lower bounds. Every two steps the ratio hull lies strictly inside its predecessor. |
| What happens at a nonzero height? | For every slope $t$ and height $h$, the row $R(t)-h$ has at most **three** linear crossings. Row 18 attains three at the actual slope $t=\delta$ and height $h=375$. |
| What if the height varies with the column? | For a polynomial $P$ of degree $d$, $R_{n,k}(t)-P(k)$ has at most $\min(n-1,d+3)$ linear crossings. The result uses successive finite differences and allows exact ties. For every $d$ a barrier attains $d+3$ on row $d+4$, at the same slope $t=5/8$. |

The exact results require no asymptotic threshold. The polynomial statement is unchanged by shifting the column origin by one. At the critical slope there are precisely two **cyclic** changes. On a line the row has one or two. When both endpoints are nonzero, it has one precisely when the endpoint signs differ. From row 3 onward the right endpoint is the preceding row’s left endpoint.

The integer replay certified all **50,005,000** cells through printed row 10,000. Row 11,000 supplied the rational enclosure of the integral used in that replay.

## The original scalar residual

Write $\rho_n=A_n-\delta B_n$. Let $m_j$ mark the first nonzero term of the new sign at the $j$th change, skipping any zeros. Lean proves the successive run length and the number $S(N)$ of changes strictly before $N$ satisfy
$$
m_{j+1}-m_j\sim\tfrac12\log m_j,\qquad S(N)\sim\frac{2N}{\log N}.
$$
More precisely, $S(N)=\Phi(N)/\pi+O(1)$ for the explicit saddle phase. The manuscript also derives natural density $1/2$ for each sign. [Sign-run proof](research/phase-spacing.md) · [Lean declarations and verification](research/verification.md).

The first corrected Lambert $W$ formula predicts every printed first-column sign through row **100,000,000**, with a strict certificate at every row. In the first 20,000 rows the leading formula misses exactly rows 1, 7, 16, 275 and 18,348. For example, at 18,348 the leading prediction is negative and the residual is positive. The scalar sequence has a different initial value: $\rho_1=1-\delta>0$, while the first printed entry is $-\delta<0$. The corrected prediction at index 1 is negative. [Contiguous certificate and replay commands](research/experiments/contiguous-first-correction.md).

For every sufficiently late crossing the corrected formula changes sign first, the true residual next, and the leading formula last. Agreement of the two predictions therefore certifies the actual sign. For the $j$th crossing the first correction can fail only in a one-sided interval of width asymptotic to $1/(36j^2)$; through row $N$ there are at most $O((N/\log N)^{8/15})$ such failures. Whether that interval ever contains another integer on the original grid remains open. [Corrected crossing theorem](research/corrected-crossings.md).

At every subsequent row $n$, let $t_n\in[0,\pi)$ be the first corrected phase modulo $\pi$ and $I_n=\operatorname{Im}C_2(W_1(n))$. If $n^2 t_n\le I_n-0.01$ the first correction is wrong. If $n^2 t_n\ge I_n+0.01$ it is right. These thresholds hold on the entire remaining grid. [Explicit one-sided test](research/moderate-bound.md#a-one-sided-test-at-every-row-beyond-one-hundred-million).

For every integer with $\log n\ge1000$, three finite corrections give a test for the first one. If the first and second predicted signs differ, the first is wrong. If the first and third agree, the first is right. In the region left undecided, a direct bound on the second-order score gives a further sign test. The interval verifier certifies opposite actual signs at the consecutive rows $2^{10000}+1131$ and $2^{10000}+1132$. Whether first-correction errors occur infinitely often on this particular grid remains open. [Phase ordering and endpoints](research/phase-brackets.md) · [Explicit error bound](research/effective-phase.md) · [Original-grid near approaches](research/near-grid.md).

Every sufficiently large interval $[N,N+H]$ with $C\log N\le H\le N$ contains at least $c\sqrt{H\log N}$ consecutive rows where the first prediction is correct, for absolute constants $c,C>0$. Both signs can occur in the block. [Proof on the original grid](research/near-grid.md#long-blocks-of-agreement-in-short-intervals).

There is also a polynomial-time test, in the number of binary digits of the row index, for whether the first correction gives the true sign. It returns **agrees**, **disagrees**, or **undecided**. Every strict verdict is correct, and for every $\varepsilon>0$ at most $O_\varepsilon(N^\varepsilon)$ rows through $N$ are undecided. A separate question is how many disagreements the test will find. [Comparison algorithm and counting proof](research/deciding-the-first-correction.md).

A single higher-order Lambert $W$ rule using $\lfloor\log\log n\rfloor$ corrections flags at most $O_\varepsilon(N^\varepsilon)$ rows through $N$ for every $\varepsilon>0$. Every unflagged sign is correct for sufficiently large $n$. A separate finite rational rule terminates at every row and certifies every strict sign it returns. With an exponential cutoff it leaves at most **six undecided rows** in each interval $[M,2^M]$ for $M\ge64$, hence $O(1+\log^* N)$ through $N$. Its worst-case computation uses $4^n$ terms. A 2-adic argument bounds the number of exact scalar zeros through $N$ by $O(1+\log^* N)$, where $\log^*$ counts iterated logarithms. These are manuscript results. [Higher-order sign rule](research/sparse-crossings.md) · [Rational certificate](research/series-signs.md) · [Exact zeros](research/two-adic-zeros.md).

Lean verifies that the largest positive residuals and the deepest negative residuals have the same logarithmic size relative to $B_n$. For each sign $s\in\{-1,1\}$,
$$
\limsup_{\substack{n\to\infty\\s\rho_n>0}}
 \frac{(\log n)^2}{n}\log\frac{s\rho_n}{B_n}=-2\pi^2 .
$$
More strongly, for every $\varepsilon>0$ and $b<-2\pi^2$, every sufficiently late interval $[N,(1+\varepsilon)N]$ contains an index of each sign whose normalized logarithm exceeds $b$. In particular the first column cannot keep the same weak sign over any fixed positive fraction of its index indefinitely. A translation by $2\pi i$ gives a lower bound for each sign. Locating the largest weighted coefficient transfers that estimate to individual residuals. [Proof of the sharp two-sided peak rate](research/scalar-amplitude.md).

## Reading and reproducing the work

- [Proofs and formalization map](research/exact-results.md)
- [Earlier saddle-point research](research/saddle-draft.md), including a proposed phase law, asymptotic crossing spacing, and the uniform estimate across each row
- [Finite certificates and replay instructions](research/experiments/README.md)
- [Lean verification and axiom audit](research/verification.md)
- [Open questions and proof status](research/questions.md)

The Lean package pins the compiler and mathlib in `lean-toolchain` and `lake-manifest.json`. From the root, run `lake exe cache get`, `lake build`, and `lake build GouldScalarRuns`. Import `KnuthGould` for the row and peak theorems and `GouldScalarRuns` for first-column spacing and counts. Paper row $n$ is Lean row $n-2$ in the public `KnuthGould` namespace.

## Sources

- Donald E. Knuth, *The Art of Computer Programming*, vol. 4, fascicle 5 (2019), §7.2.2.1, exercises 188–190. Knuth names the sign question in his [2021 interview](https://ecajournal.haifa.ac.il/Volume2021/ECA2021_S3I9.pdf), p. 4.
- W. Asakly, A. Blecher, C. Brennan, A. Knopfmacher, T. Mansour and S. Wagner, [Set partition asymptotics and a conjecture of Gould and Quaintance](https://math.sun.ac.za/swagner/gould.pdf), *J. Math. Anal. Appl.* 416 (2014), 672–682. This identifies the first-column ratio limit with the integral above.
- M. R. Powers, [Unbounded Oscillation of Euler–Gompertz Diophantine Errors from Bell and Gould Numbers](https://arxiv.org/abs/2606.20721) (2026). Powers uses the opposite residual sign.
