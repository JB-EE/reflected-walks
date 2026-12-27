# Independent check of the reflected-walk results

I found no mathematical discrepancy between the large-grid conclusions of preprint v1 and the new proofs, subject to the distinction about the explicit constant below. This was a separate AI review of the statements, proof strategy and model. It does not establish priority or constitute human peer review.

## Which walk and which gap?

The parameter $n$ counts edges along one side. Each of the 16 ordered pairs of attempted directions has weight $1/16$, including attempts with the same destination. The stationary law $\mu$ is uniform on same-color torus pairs and includes initial meetings. On folding, each interior coordinate has two representatives and each endpoint has one. The corner survival event is $\tau>t$, as confirmed by `survival_corners_folded`. The sum defining `jointAt` begins at $t+1$ and evaluates the first walker's folded position divided by $n$.

`gridQ` indexes distinct, ordered, same-color grid pairs. `root_spec` supplies a positive real eigenvalue $\lambda<1$ on both this matrix and the lifted killed matrix. `IsRadius.complex_le` bounds the modulus of every complex eigenvalue by $\lambda$. Lifting tests and averaging the nonnegative eigenvector over each fiber justifies the transfer even at walls. The paper's gap is $1-\lambda$. The eigenvalue $-\lambda$ has the same modulus. The earlier `Meeting.Three.gap` denotes the scaled difference of the two means.

## Why the alternate proof works

Write $M=\mathbb E_\mu\tau$, $e(x)=\mathbb E_x\tau$, $V=1000n^2$, $b=20n^2$. The variance estimate gives $\|e-M\|_2\le V$ on the full pair space. For $m=b,b+1$, the bound

$$
M(1-Q^m1)(x)\le |e(x)-M|+4V
$$

controls the loss when an unrestricted block replaces a killed block. Symmetry, the kernel bound after $b$ steps and Cauchy–Schwarz give error at most $15(V/M)\|f\|_2$ per replacement. Averaging consecutive times cancels the unrestricted parity mode. The resulting block errors for centered tests decrease geometrically and have a bounded sum. The argument does not require exact cancellation of the killed mode $-\lambda$.

Testing this estimate on $e-M$ against the unit-mass Perron vector gives $|(1-\lambda)^{-1}-M|=O(n^2/\log n)$. Separately, $E_t=(Q^te)(x_{\rm c})$ satisfies $E_{t+1}=E_t-S(t)$. Monotonicity of $S$ recovers single-time bounds from consecutive averages. The stable recurrence then gives

$$
S(t)=\frac{E_0}{M}(1-1/M)^t+O_u((\log n)^{-2})
$$

at $t=\lfloor u n^2\log n/\pi\rfloor$ for each fixed $u>0$. The amplitude supplies $2\log 2$ and the exponent supplies $\pi c u$. The floor contributes $O_u(1/M)$. This approximation makes no claim of a geometric law at all times.

## Scope of the conclusions

- I combined `series_means regular_limit`, `radius_comparison` and `abstract_survival` in a separate Lean check. One common constant $c$ works for both means, the reciprocal gap and every fixed positive $u$. In `Results.lean`, `intercept_limit` proves convergence to $c$ of $M/n^2-\log(n)/\pi$. The Gamma-function evaluation $c=c_{\rm r}$ in `gamma_identification` uses the explicit `squareEstimate` hypothesis. A clean axiom report does not discharge that hypothesis. Numerically the displayed constants agree with $0.651500199826\ldots$ and $1.092771400131\ldots$.
- `joint_profile` proves a uniform bounded Lipschitz test bound at each fixed $u\ge0$. The sum metric on the square includes all Euclidean one-Lipschitz tests. The usual weak-limit implication follows by differencing two tails for time intervals, freezing a bounded Lipschitz space-time test on a finite time partition, and truncating the tail using $f=1$. This explains why these tests identify the independent exponential and uniform limit.
- Independently computed integer first-hit counts at every site and survival counts agreed between the folded torus and direct grid for both starts, $1\le n\le4$ and $0\le t\le9$. At $n=2$, the stationary initial contact probability is $9/32$, $M=422/151$ and $E_0=736/151$. The companion script reproduced the paper's finite table. These checks test conventions only.

The block proof bypasses the preprint's interlacing and two-eigenmode argument. The reviewed large-grid statements alone do not assert the fixed-grid asymptotic with two positive parity coefficients at every live start.

## Additional review of the final modules

A separate read-only AI review checked the finite-grid proof and the subsequent CDF extension. The conclusions above describe the earlier large-grid review. The final source includes both extensions.

- `fixed_grid` supplies strictly positive limits for every ordered live same-color start at both parities. The connectivity argument applies for $n\ge2$. At $n=1$ the live row sums are exactly $1/2$. The two exact means and two radii, and the recurrence at $n=2$, agree with v1. These are separate declarations alongside the combined theorem.
- `scaled_tick` equates the inclusive cutoff to the event in scaled time for $n\ge2$. Subtracting a strict tail from the time-zero location law retains equality at the cutoff. Clipped ramps handle all real thresholds, including the spatial boundaries. The limiting CDF is the product of the mean-one exponential CDF and two uniform CDFs. Values at $n=0,1$ in the scaled sequence do not affect convergence. `Meeting.Box.joint_cdf_limit` is now included in `Meeting.Result.paper`.
- The review found no remaining statement mismatch. The compiler checks are recorded separately in [compiler log](lean/verification.txt). Neither review independently formalized the published square-lattice trace theorem.

## Version 1.1 review

A separate AI session compared the definitions in [OMAStatement.lean](lean/OMAStatement.lean) against the upstream Git blob and checked the change of index, time-zero convention, repeated inward attempts and the domain of the radius in [OMABridge.lean](lean/OMABridge.lean). The registered matrix includes pairs of opposite color. The proof uses the restricted radius and shows that opposite-color pairs never meet. The upstream project already has a proof of its original matrix identity. The new theorems address the separate decay question.

The literature checks led to the additional attribution in Section 9, including the antipodal resistance calculation and the stationary comparison. Those alternative literature deductions are presented in prose. The Lean project uses its own arguments for those two steps. The exact Gamma-function evaluation still takes the published trace asymptotic as input.
