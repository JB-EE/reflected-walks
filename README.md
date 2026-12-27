# First meetings of two reflected walks on a square grid

**JB-EE · Preprint v1 · 27 December 2026**

**This paper has not been peer reviewed.** At the direction of JB-EE, OpenAI Codex developed the mathematical arguments, searched the literature, drafted the manuscript and wrote the verification code. Separate AI sessions checked the reasoning and calculations. The proof has not been formally verified. The priority of the results remains open.

[Read the paper (PDF)](./Reflected-Walks.pdf) · [LaTeX source](./Reflected-Walks.tex) · [Python verification code](./reflected_walk_checks.py)

## The problem

Two walkers start at opposite corners of a square grid with $n+1$ sites per side. At every tick, each independently chooses one of the four cardinal directions with equal probability. An attempted step off the grid reverses direction. How long does it take for them to occupy the same site for the first time?

The distinction between first contact and a single snapshot matters. On a 3 × 3 grid, the probability of avoiding contact through step three is exactly $9/16$. Multiplying the unconditional probabilities of being apart at each step gives $1127/2048$. Surviving the earlier steps changes the distribution of the walkers' positions.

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

The paper uses [Ecevit and Yıldırım’s square-lattice trace formula](https://arxiv.org/abs/2208.08563). Its focus is the explicit corrections for simultaneous motion with reversal at the walls. The PDF contains the derivation and full references.

## Reproduce the finite checks

The script uses Python 3, NumPy and SciPy 1.12 or later. The release was tested with Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0. In a Python environment with these packages, run the following from the repository root.

```sh
python reflected_walk_checks.py
```

Run with assertions enabled. The script counts paths exactly for the 2 × 2 and 3 × 3 grids, then solves sparse matrix problems on grids through 17 × 17. It prints the values in Section 8 and numerical residuals. For the 3 × 3 grid it checks the exact mean of $736/151$ steps. These checks test finite cases and cannot establish the asymptotic claims.

## Build the paper

With a LaTeX installation that includes pdfLaTeX, AMS packages, MathPazo, microtype, geometry, xcolor, fancyhdr and hyperref, run both passes to resolve cross-references.

```sh
pdflatex -halt-on-error -no-shell-escape Reflected-Walks.tex
pdflatex -halt-on-error -no-shell-escape Reflected-Walks.tex
```

Corrections, counterexamples and references to prior results are welcome through [GitHub Issues](https://github.com/JB-EE/reflected-walks/issues). Please identify the relevant section or equation.
