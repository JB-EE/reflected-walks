# What the literature already gives

**JB-EE · Reflected walks v1.1 · 27 December 2026**

Two independent AI searches tried to derive the claims from earlier work, including general theorems whose abstracts do not mention reflected walkers. They found substantial overlap. We did not locate the complete second-order formulas and quantitative joint profile for this simultaneous reversal model. **Priority remains open.** A result can follow from existing methods even if the application is absent from the literature searched.

## Claims and precedents

| Claim | Assessment |
| --- | --- |
| Exponential decay at fixed size | Already anticipated in the [MathOverflow discussion](https://mathoverflow.net/questions/281364) and refined with the parity amplitudes in [Left to Solve](https://github.com/lefttosolve2/open-math-agents/issues/243639#issuecomment-7573735139). The Lean bridge gives a checkable theorem for the registered recursion. |
| Four images and order of the gap | The same Left to Solve comment gives these, along with small-grid information. [Cameron-Lyons](https://github.com/lefttosolve2/open-math-agents/issues/243639#issuecomment-7805112934) and [chalu72](https://github.com/lefttosolve2/open-math-agents/issues/386877) give bounds and related formal calculations. |
| Stopping a potential at the meeting | [Aldous and Fill, Proposition 14.5](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch14.S2.html) already stop a centered two-point potential and retain a term at the meeting site. Their clocks are independent. Here a single simultaneous tick preserves the color constraint. |
| Antipodal lattice value | [Izmailian and Huang (30), (49)–(53)](https://arxiv.org/pdf/1005.1434#page=12) and [Ecevit and Yıldırım (1.7)](https://arxiv.org/pdf/2208.08563#page=2) together yield the needed value with a sharper remainder. Section 9 gives the conversion. The lattice value itself has precedent. |
| Comparison of the stationary and quasi-stationary means | [Berestycki, Hermon and Teyssier, Theorem 1.2](https://arxiv.org/pdf/2601.03864#page=2) imply the comparison once the model-specific variance and relaxation estimates are available. Section 9 gives this deduction using one Poisson clock for the pair. It does not transfer a continuous-time survival expansion to an individual discrete tick. |
| General exponential approximation | [Oliveira, Theorem 3.2](https://arxiv.org/pdf/1109.5684#page=17) treats unions of targets with equal stationary means, under quantitative mixing and overlap hypotheses. The four signed graphs intersect at walls. The theorem requires estimates on these overlaps and its general approximation does not identify our correction coefficient. |
| Independence of exit time and site | [Aristoff, Lelièvre and Simpson, Theorem 4.3](https://arxiv.org/pdf/1401.4500#page=5) establish exact independence for a quasi-stationary initial law. Here the start is deterministic and the analysis must also identify the limiting spatial law. |
| Distinguishing the mean from the long-time scale | [Le Vot et al.](https://arxiv.org/pdf/2201.05388) study both for confined Brownian encounters. Their continuum model and numerical findings do not supply this discrete intercept. |

## Where the remaining question lies

The central model-specific step is Lemma 3 of the [paper](Reflected-Walks.pdf). The location observable $h$ grows at exceptional sites. A weak limit for the location alone cannot justify replacing its first-contact average by its uniform spatial average with an $O(1/\log n)$ error. This replacement is needed under both the stationary and the opposite-corner starts. It lets a known antipodal Green value enter the difference between the two normalized times. The time correction also needs control of the alternating eigenmode or an alternative discrete-time argument such as the one in Lean.

The most useful challenges would be an earlier result implying this singular averaging bound, a direct specialization giving both intercepts for this rule, or a prior joint estimate with the same start and rate. We make no priority claim for the individual cycle sums, the existence of exponential tails, the general mechanism of exit independence, or the numerical lattice constant.

## Other settings checked

[Zhang, Tan and Krishnamachari, Theorem 2](https://arxiv.org/pdf/1408.2005#page=6) use a relative-walk spectral sum for a uniform start on a periodic torus. A single displacement hitting zero differs from the minimum over four dependent sign choices. The finite-state encounter formulas of [Giuggioli and Sarvaharman](https://doi.org/10.1088/1751-8121/ac8587) are relevant to first-contact distributions. A finite formula still requires an asymptotic analysis. A wall step that holds the walker in place would change our transition matrix.

The searches covered general hitting and meeting theorems, coalescing walks, quasi-stationarity, lattice resistance, finite encounter distributions, boundary conventions, periodic Green functions and the original problem discussions. They were targeted literature searches, with no exhaustive coverage of unpublished material, conference proceedings or recent filings.

## The exact average in Section 4

The component sums are classical. We found no earlier statement of the entire average for the four reflected images of two synchronous walkers whose attempted exits reverse. This search does not establish priority. We would describe the result as a model-specific evaluation by classical finite sums.

### An attribution-ready derivation

Put $L=2n$, $\alpha=\log(1+\sqrt 2)$ and $q=\exp(-2\alpha)=3-2\sqrt 2$. For the centered two-step Green function $G$, write $h(a)=G(2a_1,0)+G(0,2a_2)+G(2a)$. The bar means the **uniform** spatial average on the torus. Define

$$
 A_L=\sum_{j=1}^{L-1}\csc^2(\pi j/L),\qquad
 B_L=\sum_{j=0}^{L-1}\frac{1}{1+\sin^2(\pi j/L)}.
$$

For a doubled coordinate, averaging leaves only frequencies $0$ and $L/2$. Thus the two line terms of the one-step kernel contribute $2(A_L+B_L)$ after multiplication by $L^2$. In the doubled plane the surviving nonzero modes have weights $1,1,1/2$. Passing from the one-step to the centered two-step kernel subtracts $1/2$ from each of the three terms. This yields

$$
 L^2\bar h=2(A_L+B_L)+1,\qquad
 \bar h=\frac23+\frac{\sqrt2}{L}\frac{1+q^L}{1-q^L}+\frac{1}{3L^2}.
$$

The finite identity gives the full correction to the spatial average. To infer a finer correction for the first meeting time one would also need finer control of $\mathbb E_\nu h(A_\tau)-\bar h$. The current bound for that difference is $O(1/\log n)$, larger than the $1/L$ correction.

### Primary sources and substitutions

1. **Cycle Green function.** E. W. Montroll and G. H. Weiss, [“Random Walks on Lattices. II”](https://doi.org/10.1063/1.1704269), *J. Math. Phys.* **6** (1965), 167–181, p. 171, (II.19a–b). Their nearest-neighbor cycle return generating function is $P(0,z)=L^{-1}\sum_j(1-z\cos(2\pi j/L))^{-1}$. Since $1+\sin^2 x=(3-\cos(2x))/2$, our $B_L$ is $(2L/3)P(0,1/3)$. Their root $(1-\sqrt{1-z^2})/z$ becomes $q$. This is a specialization of their result.

2. **Both sums for even lengths.** P. S. Bruckman, [solution to H.-J. Seiffert’s problem H-460](https://www.fq.math.ca/Scanned/31-2/advanced31-2.pdf#page=4), *Fibonacci Quarterly* **31** (1993), 190–192. In (15), p. 192, set $x=1$, so $\theta=\alpha$. The sum for $1\le j<n$ equals $n\coth(2n\alpha)/\sqrt2-3/4$. Double it and restore $j=0,n$ with weights $1,1/2$ to get $B_L=L\coth(L\alpha)/\sqrt 2$. Part (c), from (18), gives $2(n^2-1)/3$ for the interior half of $A_L$. Doubling and adding the midpoint gives $A_L=(L^2-1)/3$.

3. **The same two rows in a single periodic walk.** I. Lohmar and J. Krug, [“Diffusion-limited reactions and mortal random walkers in confined geometries”](https://arxiv.org/pdf/0811.3901), *J. Stat. Phys.* **134** (2009), 307–336, [DOI](https://doi.org/10.1007/s10955-009-9680-x). Use their (1), or Appendix B, (50), for the periodic square lattice. Set $L_1=2$, $L_2=L$, with the two opposite attempts in the short direction counted separately. Subtract the zero mode and let the survival parameter tend to one. Define

$$
 F=\lim_{\xi\uparrow1}\left(P^*(0;\xi)-\frac{1}{2L(1-\xi)}\right).
$$

The nonzero terms have denominators $\sin^2(\pi j/L)$ and $1+\sin^2(\pi j/L)$, so $2LF=A_L+B_L$. Consequently $\bar h=4F/L+L^{-2}$. This last identification is our deduction. The source studies a periodic lattice.

4. **Hyperbolic form.** J. S. Dowker, [“Heat-kernels on the discrete circle and interval”](https://arxiv.org/pdf/1207.2096#page=7) (2012), (18). Take $p=L$, zero twist and $\sinh\gamma=1$. After multiplication by $4L$ this gives $B_L=L\coth(L\alpha)/\sqrt2$.

5. **The exact shifted sum.** L. Smajlović, Z. Šabanac and L. Šćeta, [“Relations between Chebyshev, Fibonacci and Lucas polynomials via trigonometric sums”](https://arxiv.org/pdf/2403.12516#page=12), 2024 preprint, Corollary 5.3, (5.6). With $m=n$ their right-hand side is $mQ_{2m}/P_{2m}$. Their Pell-Lucas number is half the value of the corresponding polynomial at one, as specified on p. 5. For even $L$, $Q_L=\cosh(L\alpha)$ and $P_L=\sinh(L\alpha)/\sqrt2$. This is exactly $B_L$.

### Scope of the search

The search covered cycle resolvents, cosecant and shifted trigonometric sums, Pell numbers, periodic walks on rectangles, bounded-lattice first encounters, reflected images and Green functions. [Giuggioli and Sarvaharman (2022)](https://doi.org/10.1088/1751-8121/ac8587) provide related first-encounter work. Boundary holding and exit reversal have different transition laws, so the word “reflecting” alone does not identify the model. The [earlier Left to Solve discussion](https://github.com/lefttosolve2/open-math-agents/issues/243639#issuecomment-7573735139) already uses four images. The scope for an original contribution is the exact combination for this observable and the control of its first-contact average. Its priority remains unverified.

A conservative sentence for a future revision is “Averaging the doubled coordinates in the reflected potential reduces the calculation to two classical cycle sums (Bruckman, H-460, (15) and (18)), giving the following exact uniform average.” The finite evaluation in the accompanying Lean code is self-contained.
