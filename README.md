# First meetings of two reflected walks on a square grid

**JB-EE · Preprint v1.1 · 27 December 2026 · Awaiting human peer review**

[Paper](Reflected-Walks.pdf) · [Verification companion](Reflected-Walks-Verification.pdf) · [Lean project](lean/) · [Literature review](Literature.md) · [AI audit](Independent-review.md)

Two walkers start at opposite corners of a square with $n+1$ sites per side. Every tick they independently choose one of four cardinal directions uniformly. An attempted exit reverses direction. How long until their first meeting?

**For a fixed grid the tail decays exponentially, with separate positive amplitudes at even and odd times.** When the grid grows, the starting corners add about $0.4412712\,n^2$ ticks to the mean relative to the long-time decay scale. After rescaling, the meeting time and site approach independent exponential and uniform laws.

## What changed in v1.1

The [original preprint](https://github.com/JB-EE/reflected-walks/tree/678fd121142b1a4253c833fdddcc08f8de070abd) is preserved. Sections 8 and 9 now describe the verification and give additional antecedents. The three formulas in Theorem 1 are unchanged.

- [ReflectedWalk.lean](lean/ReflectedWalk.lean) collects the main results. The project proves convergence to a common constant, the asymptotic formulas with error bounds, the joint CDF limit and the fixed-grid result. Some proofs differ from the paper.
- [OMABridge.lean](lean/OMABridge.lean) proves decay directly for the rational `survive` function in [Left to Solve's formulation of MO 281364](https://github.com/lefttosolve2/open-math-agents/blob/8ce2a8367715788ee0dde34874763db6918ae64d/statements/mo-281364.lean). Its index $r$ corresponds to $n=r+1$. Opposite colors never meet, so the full matrix on all distinct pairs has radius one. Our decay rate uses the same-color restriction.
- [Verification instructions](lean/README.md) and [compiler log](lean/verification.txt) cover 122 modules. Five Python programs include exact history checks and floating-point comparisons.

**The closed form has one external input.** Lean proves that the constant exists and proves the result with the Gamma-function value conditional on [Ecevit and Yıldırım, Theorem 1, (1.7)](https://arxiv.org/pdf/2208.08563#page=2). The trace theorem is a named premise. The [identification proof](lean/Identify.lean) shows that a vanishing normalized remainder along a single divergent subsequence would suffice.

## Main claims

Let $\tau$ be the first meeting time and $\lambda$ the spectral radius of the transition matrix restricted to distinct pairs of the same checkerboard color, with transitions to a meeting removed. The paper derives the following limits as the grid grows, using natural logarithms.

$$
\frac{\mathbb{E}[\tau]}{n^2} - \frac{\log n}{\pi} \longrightarrow 1.0927714001\ldots
$$

$$
\frac{1}{n^2(1-\lambda)} - \frac{\log n}{\pi} \longrightarrow 0.6515001998\ldots
$$

The constants differ by $2\log(2)/\pi$. Theorem 1 gives their exact forms, error bounds and a correction to the exponential survival law. Section 7 also derives a joint limit in which the scaled waiting time and meeting position become independent, with the position uniform on the unit square.

## Earlier work

The question originated on [MathOverflow 281364](https://mathoverflow.net/questions/281364). Mateusz Kwaśnicki pointed to the killed Markov chain in the original discussion. In [Left to Solve issue 243639](https://github.com/lefttosolve2/open-math-agents/issues/243639#issuecomment-7573735139), ckpxgfnksd-max gave the four reflected images, the order of the gap, and a small-grid calculation. See also [issue 386877](https://github.com/lefttosolve2/open-math-agents/issues/386877) for exponential bounds and a recurrence.

The antipodal lattice value also follows from [Izmailian and Huang’s resistance expansion](https://arxiv.org/pdf/1005.1434#page=12) together with the trace formula. [Berestycki, Hermon and Teyssier](https://arxiv.org/pdf/2601.03864#page=2) give another route to the comparison in Section 6 once the variance estimate is available. Section 9 explains these connections. The question of priority concerns the singular first-contact estimate and its consequences under this exact boundary rule. Priority remains open.

## Authorship and review

OpenAI Codex developed the mathematical arguments, searched the literature and wrote the paper, Lean formalization and verification programs under JB-EE’s direction. Separate AI sessions audited the arguments, code and scope of the claims. Human review is welcome, especially of Lemma 3, the change of initial law and the literature comparison in Section 9.

## Reproduce the finite checks

The script uses Python 3, NumPy and SciPy 1.12 or later. The release was tested with Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0. In a Python environment with these packages, run the following from the repository root.

```sh
python reflected_walk_checks.py
```

Run with assertions enabled. The script counts paths exactly for the 2 × 2 and 3 × 3 grids, then solves sparse matrix problems on grids through 17 × 17. It prints the values in Section 8 and numerical residuals. For the 3 × 3 grid it checks the exact mean of $736/151$ steps. These checks test finite cases and cannot establish the asymptotic claims.

## Build the paper and companion

[Paper source](Reflected-Walks.tex) · [Companion source](Reflected-Walks-Verification.tex)

With a LaTeX installation that includes pdfLaTeX, AMS packages, MathPazo, microtype, geometry, xcolor, fancyhdr, booktabs, Helvetica, Courier and hyperref, run both passes to resolve cross-references.

```sh
pdflatex -halt-on-error -no-shell-escape Reflected-Walks.tex
pdflatex -halt-on-error -no-shell-escape Reflected-Walks.tex
pdflatex -halt-on-error -no-shell-escape Reflected-Walks-Verification.tex
pdflatex -halt-on-error -no-shell-escape Reflected-Walks-Verification.tex
```

Corrections, counterexamples and references to prior results are welcome through [GitHub Issues](https://github.com/JB-EE/reflected-walks/issues). Please identify the relevant section or equation.
