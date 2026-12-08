# Questions that remain

1. **Exact zeros.** Does any cell satisfy $A_{n,k}=\delta B_{n,k}$? Every such equality would make the Euler–Gompertz constant rational. The converse needs an additional argument since the triangle need not contain every rational. The shape theorem allows ties, including several cells at an arbitrary rational slope.
2. **Integer phase crossings.** Can one determine the sign of every first-column residual by rounding an explicit expression? The earlier saddle draft gives exceptional sets and an implicit phase. A bound small compared with the grid spacing still leaves grid points that fall within the error interval.
3. **Effective asymptotics.** Give explicit constants and a numerical starting row for each of the phase and amplitude estimates, or exhibit a counterexample to an estimate. Do the residual magnitudes tend to infinity along every index?
4. **Best polynomial crossing bound.** The unrestricted bound is sharp for every degree at slope $5/8$. For the specific slope $\delta$, which positive degrees attain $d+3$, and what restrictions on the coefficients improve the bound?
5. **Contraction rates.** The rational row intervals are tiny in the experiments. Determine sharp upper and lower asymptotics of their diameter uniformly across all rows. The elementary $1/n$ bound is sufficient for uniqueness and uniform convergence.

## Scope of the proofs

The exact triangle theorems and their audit are in the [verification report](verification.md). The [first-column proof](phase-spacing.md) derives the run lengths from one error estimate on integer samples. The [signed-amplitude proof](scalar-amplitude.md) derives the peak constant for each sign independently of that estimate. The [longer analytic draft](saddle-draft.md) also estimates the continuously interpolated phase, its derivatives, and the signs across an entire row. The verification report gives the scope of the Lean development. Independent review and publication priority remain open. The 10,000-row replay uses integer arithmetic outside Lean.
