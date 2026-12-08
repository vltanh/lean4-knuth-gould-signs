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

Write $\rho_n=A_n-\delta B_n$. The first column asks how the **same sign persists across successive rows**. In the manuscript proof, if $m_j$ marks the first nonzero term of each successive run, then $m_{j+1}-m_j\sim \tfrac12\log m_j$. The number of changes through $N$ is asymptotic to $2N/\log N$, and each sign has density $1/2$. [Proof of the sign-run law](research/phase-spacing.md). In the finite certificate, the 215 complete runs starting between rows 9,000 and 10,000 have length four or five. For comparison, $\tfrac12\log(10{,}000)\approx4.61$.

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

The Lean package pins the compiler and mathlib in `lean-toolchain` and `lake-manifest.json`. From the root, run `lake exe cache get` followed by `lake build`. `KnuthGould.lean` imports the project. Paper row $n$ is Lean row $n-2$ in the public `KnuthGould` namespace.

## Sources

- Donald E. Knuth, *The Art of Computer Programming*, vol. 4, fascicle 5 (2019), §7.2.2.1, exercises 188–190. Knuth names the sign question in his [2021 interview](https://ecajournal.haifa.ac.il/Volume2021/ECA2021_S3I9.pdf), p. 4.
- W. Asakly, A. Blecher, C. Brennan, A. Knopfmacher, T. Mansour and S. Wagner, [Set partition asymptotics and a conjecture of Gould and Quaintance](https://math.sun.ac.za/swagner/gould.pdf), *J. Math. Anal. Appl.* 416 (2014), 672–682. This identifies the first-column ratio limit with the integral above.
- M. R. Powers, [Unbounded Oscillation of Euler–Gompertz Diophantine Errors from Bell and Gould Numbers](https://arxiv.org/abs/2606.20721) (2026). Powers uses the opposite residual sign.
