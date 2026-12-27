# First meetings of two reflected walks on a square grid

**JB-EE · Lean verification v1.1 · 27 December 2026**

[Earlier preprint v1](https://github.com/JB-EE/reflected-walks/blob/678fd121142b1a4253c833fdddcc08f8de070abd/Reflected-Walks.pdf) · [Companion source](../Reflected-Walks-Verification.tex) · [Lean entry point](ReflectedWalk.lean) · [Independent AI review](../Independent-review.md) · [Literature note](../Literature.md)

At JB-EE's direction, OpenAI Codex developed the proofs, wrote the code and prepared the verification companion. Separate AI sessions reviewed the arguments and their correspondence with the paper. There has been no human peer review. Priority remains open. The main paper and its companion are in the parent directory.

## What to check first

The combined statement is `Meeting.Result.paper` in [ReflectedWalk.lean](ReflectedWalk.lean). [Results.lean](Results.lean) defines `Main` and `intercept`. The project proves existence of one common constant, the three second-order formulas in Theorem 1 with this constant, quantitative joint tails, convergence of the joint CDF at every real threshold, the spectral interpretation and both positive fixed-size parity limits. The exact small-grid results are separate declarations. The code uses an alternate proof for several parts, especially Sections 6 and 7. It checks conclusions directly and does not certify each sentence in the preprint.

**One published input supplies the closed form.** In the notation of the paper, $M$ is the expected time under the stationary same-color law, $E_0$ is the expected time from opposite corners, and $D=1/(1-\lambda)$. Lean proves that $M/n^2-\log(n)/\pi$ converges to $c_*$ and that $D/n^2$ has the same intercept, while $E_0/n^2$ has intercept $c_*+2\log(2)/\pi$. Each error is $O(1/\log n)$. The correction to strict survival at time $\lfloor un^2\log(n)/\pi\rfloor$ is $e^{-u}(2\log 2+\pi c_*u)/\log n$ with remainder $O_u(1/\log^2 n)$ for fixed $u>0$. The proof gives loose constants and makes no accuracy promise for small grids.

`gamma_identification` in [Results.lean](Results.lean) identifies the intercept with the Gamma-function expression using a visible hypothesis. `named_main` then substitutes that value in the three estimates. [Identify.lean](Identify.lean) proves unconditionally that the normalized lattice remainder converges to $2(c_*-c_{\rm r})$. Its `main_on_subsequence` needs only convergence to zero along one sequence of grid sizes tending to infinity. Neither external premise is hidden as an axiom or a proof placeholder.

## Left to Solve

[OMAStatement.lean](OMAStatement.lean) contains the original namespace and all definitions from the pinned [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/8ce2a8367715788ee0dde34874763db6918ae64d/statements/mo-281364.lean), Git blob `6b7c71ef638043fb185ded6326058ba40ab03e77`. Only the imports, comments and surrounding commands differ. [The upstream proof](https://github.com/lefttosolve2/open-math-agents/blob/8ce2a8367715788ee0dde34874763db6918ae64d/proofs/mo-281364.lean) establishes the matrix identity. This repository omits the statement-file placeholder for that identity and depends on no upstream proof. The source excerpt is credited to the Left to Solve contributors under [Apache 2.0](OMA-LICENSE.txt), with their [notice](OMA-NOTICE.txt).

[OMABridge.lean](OMABridge.lean) uses those definitions directly. The side has $r+2$ sites, so $n=r+1$ in the paper.

| Declaration in `OMA.S_mo_281364` | Statement |
| --- | --- |
| `move_eq` and `survival_count` | For every size, every pair and all times, the original rational survival probability cast to the reals equals the number of avoiding histories divided by $16^t$. |
| `from_corners` and `opposite` | The corner case is exactly the survival function used in the paper. Different colors survive forever. |
| `fixed_decay` and `corners_decay` | A common radius strictly between zero and one yields positive limits after dividing by its powers for every distinct same-color start along each parity. |
| `growing_decay` | At the scaled time, the original rational recursion has the first correction with the intrinsic intercept. |

The rate belongs to the same-color restriction. The upstream matrix also includes opposite-color starts. This work supplements the discussion in [#243639](https://github.com/lefttosolve2/open-math-agents/issues/243639) and [#386877](https://github.com/lefttosolve2/open-math-agents/issues/386877). No upstream acceptance or endorsement is implied.


## Reading the formalization

Both walkers move on every tick. A proposed exit reverses direction. We count all 16 pairs of attempted directions with their multiplicities. Time zero is included. The torus has side $L=2n$ and the original grid has $n+1$ sites per side. Uniform ordered pairs with matching colors on the torus fold to the stationary same-color law on the grid, including the diagonal. Each coordinate has one lift at an endpoint and two in the interior. The spectral calculation deletes the diagonal. Values at $n=0$ are sequence conventions. The scaled-time CDF interpretation begins at $n=2$.

| Preprint | Where to verify |
| --- | --- |
| Model and initial law | [Projection.lean](Projection.lean), [Model4.lean](Model4.lean) and [Fold3.lean](Fold3.lean) connect occupations and survival to reflected histories with weights $16^{-t}$. |
| Fixed grid | [VarGrid.lean](VarGrid.lean) and [Spectral.lean](Spectral.lean) identify the original and lifted radii, including domination of complex eigenvalues. [FixedLimit.lean](FixedLimit.lean), [GridPositive.lean](GridPositive.lean) and [FixedGrid.lean](FixedGrid.lean) prove positive parity limits at every live start. The proof handles $n=1$ separately. |
| Section 3 | [Stop3.lean](Stop3.lean) gives the stopped potential. [Index3.lean](Index3.lean) accounts for the missing alternating mode. [Antipode3.lean](Antipode3.lean) estimates the opposite corner. [Gap3.lean](Gap3.lean) treats the difference of means, distinct from the spectral gap. |
| Convergence at the origin | [Regular.lean](Regular.lean) controls the change in the desingularized lattice sum under arbitrary integer refinement. [OriginSeries.lean](OriginSeries.lean) combines it with the square shells. [Results.lean](Results.lean) proves convergence to the intrinsic constant. |
| Sections 4 and 5 | [Trace4.lean](Trace4.lean) evaluates the uniform trace. [SectionFour.lean](SectionFour.lean) treats first contact. [Place.lean](Place.lean) includes the unit-square integral and covers Euclidean one-Lipschitz functions. |
| Section 6 | [VarBound.lean](VarBound.lean), [Smooth.lean](Smooth.lean) and [Spectral.lean](Spectral.lean) prove the second moment, block estimate and radius comparison. The gap used is $1-\lambda$, since the other parity has eigenvalue $-\lambda$. |
| Section 7 | [WalkRec.lean](WalkRec.lean) and [Survival.lean](Survival.lean) prove the correction at a single tick. [PlaceProfile.lean](PlaceProfile.lean) gives the strict joint tail uniformly over the bounded Lipschitz class, including $u=0$. [JointCDF.lean](JointCDF.lean) proves joint convergence directly through products of clipped ramps and all real thresholds. |
| Finite grids | [ExactOne.lean](ExactOne.lean), [ExactMean.lean](ExactMean.lean) and [ExactRadius.lean](ExactRadius.lean) prove the first two sizes, including the recurrence at $n=2$. [SmallGrid.lean](SmallGrid.lean) checks the counterexample to multiplying snapshot probabilities. Larger table entries are numerical. |

## Lattice reference

Write $F_L=\sum_{k\ne0} (1-\theta_k)^{-1}$ with $\theta_k=(\cos(2\pi k_1/L)+\cos(2\pi k_2/L))/2$. The sole additional input to `conditional_rate` is `squareEstimate`, the following uniform estimate for all sufficiently large even $L$.

$$
\left|F_L - \frac{2 L^2}{\pi}
\left(\log L+\gamma+\log\frac{4\sqrt{2\pi}}{\Gamma(1/4)^2}\right)\right|\le B.
$$

[F. Ecevit and C. Y. Yıldırım, Theorem 1, (1.7)](https://arxiv.org/pdf/2208.08563#page=2) supplies this estimate. Their $F_L^{\rm sq}$ equals **four times** the trace of the combinatorial Laplacian pseudoinverse. [Published3.lean](Published3.lean) formalizes the finite implication for $G(0)$, including the subtraction of the alternating mode and the change from $\log L$ to $\log n$. No theorem in this bundle claims a proof of `squareEstimate` itself. It is a proposition passed as an argument. The axiom audit reports foundational dependencies, and the argument remains visible in the theorem type.

### Independent review

An independent AI review checked the potential identity and the published normalization. It identified a radius error in an early draft of the alternative finite argument. If $S_M$ and $A_M$ are the unsigned and alternating square sums of $1/(i^2+j^2)$, and $D_M$ is the alternating diamond sum, the exact identity is $A_{2M}+D_{2M}=S_M-S_{2M}$. At $M=1$, replacing the first term by $A_M$ would give $-3$ instead of $-31/10$. Alternating cancellation gives the separate inequality $|2A_M-(S_M-S_{2M})|\le20/M$. This correction concerns the new proof. The preprint uses a different argument.

A second AI reviewer checked the Lean statements against the paper, including absorption, multiplicities, signs, the normalization of the trace and the distinction between the two gaps. The reviewer identified a missing explicit identification of the forward survival probabilities with the folded path counts and then supplied [Fold3.lean](Fold3.lean). These results are included in the rebuild. Another session implemented an independent sparse solve on the original grid. OpenAI Codex and additional AI sessions produced the code, note and review under JB-EE's direction. No human peer review has taken place. The v1.1 audit also checked the new correspondence with the upstream definition.

## How to reproduce

Use Python 3.9 or newer, Git, elan and a working mathlib cache or network access. In the directory containing `lakefile.toml` run

```sh
lake update
lake exe cache get
lake env python3 check.py --jobs 4
python3 checkerboard.py
python3 exact.py
python3 numerics.py
python3 reflected_walk_checks.py
python3 test_joint.py
```

Lean and mathlib are pinned to v4.16.0. The recorded run used the official Linux Lean binary and cached mathlib dependencies on `LEAN_PATH`. The Lake configuration was parsed separately. The compiler and the cache are omitted. The recorded check compiled the entire local project from scratch in a fresh directory. Output order within independent branches can vary. Reduce `--jobs` to save memory.

[check.py](check.py) compiles the sources in import order in an empty directory, with warnings as errors. [verification.txt](verification.txt) records the compiler version, source digests, theorem types and 505 axiom reports across 122 modules. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The number of reports counts inspection commands and can include repeated declarations. The checker rejects proof placeholders and additional declared axioms in the local sources.

[checkerboard.py](checkerboard.py) checks the rotation identity for radii 1 through 29. [exact.py](exact.py) compares rational Poisson solves for sizes 1 through 5 to the closed form evaluated in $\mathbb Q(\sqrt 2)$. Both use standard Python. [numerics.py](numerics.py) requires NumPy and SciPy. The recorded run used Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0. It checks the stopping identity at all 7,668 same-color ordered starts for sizes 1 through 8 and samples the Fourier formulas through $n=512$. Floating-point residuals can vary by platform. The corresponding text files contain the results. These tests support implementation checks and cannot establish limiting estimates.

For the prior-work search and precise specializations, see [Literature.md](../Literature.md).

[reflected_walk_checks.py](reflected_walk_checks.py) is the public v1 table script. [test_joint.py](test_joint.py) independently compares first-hit locations and projected live states on the grid and torus. The exact replay checks 4 sizes, 2 starting laws and 10 times per law. It also checks strict joint tails by a sparse continuation solve and direct first-hit summation for three grid sizes and six scaled thresholds. Outputs are in the matching text files.

