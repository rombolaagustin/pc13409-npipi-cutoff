# A nucleon–pion threshold inside the domain kept by the Nππ cutoff

Agustin Mariano Rombolá, independent researcher. December 2026.

**Problem.** PC-13409, posed from Appendix B of M. T. Hansen, F. Romero-López and S. R. Sharpe, *Finite-volume formalism for Nππ at maximal isospin*, JHEP 02 (2026) 221, [arXiv:2509.24778](https://arxiv.org/abs/2509.24778) (HRS below).

The question is whether, at $`M_\pi/M_N=0.2`$, higher-loop diagrams or nonsymmetric external momenta put physical-sheet singularities from $`N\pi\pi\pi`$ states inside the region kept by the cutoff proposed there, in the three-particle irreducible kernel or in the subtracted K matrix $`K_{\mathrm{df},3}`$.

**Answer.** Yes. For $`M_\pi/M_N=0.2`$ and every $`1.255\le E/M_N<1.6`$, the proposed cutoff keeps a physical-sheet singularity due to an $`N\pi\pi\pi`$ state. It comes from a one-loop diagram of the three-particle irreducible (3PI) kernel with nonsymmetric external momenta; from $`E/M_N=1.256`$ on that diagram also has it for symmetric ones, but there its square-root term can cancel in the full kernel (section 2). The kept values of the pair masses that avoid it are given by two quadratic equations, (6) and (7).

What is assumed or left open: in the full kernel, that the vertex $`N\pi\to\pi+N\pi`$ does not vanish at the singular point (section 2; it does not at tree level in chiral perturbation theory); other Landau singularities on the restricted domain, and the size of the effect in a spectrum, are not studied.

Units $`M_N=M=1`$ in numbers, $`m=M_\pi`$, metric $`(+,-,-,-)`$, overall rest frame $`P=(E,\mathbf 0)`$. The cutoff function for a pion (nucleon) spectator vanishes when the squared mass $`s`$ of the other two particles is at or below $`\sigma_\pi^{\min}`$ ($`\sigma_N^{\min}`$). The proposal of HRS (eqs. B.7, B.8) is $`\sigma_\pi^{\min}=\sigma_{\min}(E)`$ with

```math
\sigma_{\min}(E)=1.04^2+(1.192^2-1.04^2)\left[\frac{E-1.24}{0.36}\right]^2 .
```

"Threshold" without qualification is the pair threshold $`(M+m)^2`$.

## 1. The diagram

An initial pion with momentum $`r`$ passes by while the other two particles scatter and emit a final pion $`r'`$; then $`r`$ is absorbed:

```math
N\pi \to r' + [N\pi],\qquad [N\pi] + r \to N\pi .
```

With contact vertices this is a bubble. Between the vertices the state is $`N\pi`$ plus the external pions $`r`$ and $`r'`$, so its only cut in the total-energy channel is $`N\pi\pi\pi`$ and the diagram is 3PI. It exists at $`I=5/2`$: in $`p\pi^+\pi^+`$ the loop contains $`p\pi^0`$ or $`n\pi^+`$.

The bubble depends on the external momenta only through

```math
W^2=(P-r-r')^2 ,
```

and has a square-root branch point on its physical sheet at $`W^2=(M+m)^2`$. HRS analyse a tree diagram (their fig. 6), two loop diagrams of the 3PI kernel with a threshold at $`(P-r)^2=(M+2m)^2`$ (fig. 7), and two loop diagrams for $`K_{\mathrm{df},3}`$ (fig. 8). The threshold in $`W^2`$, which involves an initial and a final pion together, is not among the singularities they discuss.

## 2. It is reached on the physical sheet

Let the spectator be a pion with real momentum of size $`p`$, and let the pair have squared mass $`s`$. In the pair rest frame the pion has energy $`e=(s+m^2-M^2)/(2\sqrt s)`$ and momentum $`q\,\mathbf n`$, with $`q=i\kappa`$ and $`\kappa^2=m^2-e^2>0`$ below threshold. The pair has energy $`Q_0=(E^2+s-m^2)/(2E)`$ in the overall frame; put $`\gamma=Q_0/\sqrt s`$, the Lorentz factor of the pair.

Take opposite spectators, $`\mathbf p'=-\mathbf p`$, equal pair masses $`s'=s`$, and $`\mathbf n=\mathbf n'`$ parallel to $`\mathbf p`$. Then

```math
W^2=f(s)=E^2-4E\,e\gamma+4m^2\gamma^2 , \tag{1}
```

which is real for all $`s`$, above and below threshold.

Lower $`s`$ from its largest value $`(E-m)^2`$. For $`E>M+2m`$ the starting point has three real particles in the initial and final states. For $`E\le M+2m`$ it is reached from there by lowering $`E`$ at $`s=(E-m)^2`$, where $`W^2`$ rises only to $`1.37`$ at $`E=1.255`$. $`W^2`$ stays below $`(M+m)^2`$, also where the pair crosses its own threshold, until it equals $`(M+m)^2`$ at $`s=\sigma^*(E)`$, given by eq. (6). The table compares $`\sigma^*`$ with the cutoff. Its last column is where the same happens for fully symmetric external momenta ($`\mathbf p'=\mathbf p`$, $`r'=r`$, $`\mathbf n\perp\mathbf p`$), for which $`W^2=E^2-4E\,e\gamma+4m^2`$ (`scripts/check_path.py`).

| $`E`$ | $`\sigma_{\min}`$ | $`\sigma^*`$ | symmetric momenta |
|---|---|---|---|
| 1.30 | 1.0910 | 1.1272 | 1.1263 |
| 1.40 | 1.1486 | 1.2270 | 1.2248 |
| 1.50 | 1.2586 | 1.3267 | 1.3233 |
| 1.59 | 1.4023 | 1.4165 | 1.4118 |

Along the path the bubble is evaluated at real $`W^2`$ below its branch point, so the path never leaves the physical sheet and ends on the singularity. The same holds for the symmetric momenta.

**No cancellation.** At $`s=\sigma^*`$ in configuration (1), $`r'`$ is the parity image of $`\bar r`$. By time reversal and real analyticity, the second vertex is then the complex conjugate of the first, up to a sign common to all loop states. The coefficient of the square root at the threshold is therefore a sum of $`|A|^2`$ over the $`N\pi`$ charge and spin states, where $`A`$ is the $`N\pi\to\pi+N\pi`$ vertex of the kernel, that is, the part irreducible in the total-energy channel. It vanishes only if every $`A`$ does. This does not happen for generic couplings, for example with an $`NN\pi\pi\pi`$ contact term, and we assume it does not happen in QCD. At tree level in chiral perturbation theory $`A`$ does not vanish at any of the energies tried between $`1.2553`$ and $`1.5999`$ (`scripts/vertex.py`). The other choices of initial and final pion have $`W^2`$ strictly below $`(M+m)^2`$ there, by (2) and (4).

*Symmetric momenta (corrected 30 December 2026).* An earlier version claimed the same for them. That was wrong: the mirror reflection that maps $`r`$ to $`\bar r`$ also rotates the nucleon spin, so the coefficient is not a sum of $`|A|^2`$. At leading order in chiral perturbation theory with $`g_A=1.27`$ it changes sign and vanishes near $`E=1.53`$, although $`A\neq0`$. The one-loop diagram alone is still non-analytic there, but with nucleon spin its square-root term can also vanish at isolated energies, which leaves a weaker branch point. The answer does not use this case.

**$`K_{\mathrm{df},3}`$.** As HRS explain, it inherits the singularities of the 3PI kernel.

## 3. Exact boundary

Write each external pion as $`r=eU+ib`$, with $`U`$ a real unit timelike vector, $`b\cdot U=0`$, $`b^2=-\kappa^2`$, $`e^2+\kappa^2=m^2`$. For a pion from a pair below its threshold, $`U`$ is the pair four-velocity. For a pion of real momentum, $`e=m`$ and $`b=0`$. Then

```math
\mathrm{Re}\,W^2=E^2-2E(eU_0+e'U_0')+2m^2+2(ee'\,U\cdot U'-b\cdot b').
```

Set $`C=U_0U_0'+\sqrt{(U_0^2-1)(U_0'^2-1)}`$. Cauchy–Schwarz gives $`|U\cdot U'|\le C`$. From $`b\cdot U=0`$ one has $`b_0^2\le\kappa^2(U_0^2-1)`$ and $`|\mathbf b|^2\le\kappa^2U_0^2`$, so $`-b\cdot b'\le\kappa\kappa' C`$. Finally $`|ee'|+\kappa\kappa'\le m^2`$ and $`C\le U_0^2+U_0'^2-1`$. Hence

```math
\mathrm{Re}\,W^2\le\tfrac12(h+h'),\qquad h=E^2-4E\,eU_0+4m^2U_0^2 . \tag{2}
```

For a pion from a pair with spectator mass $`m_s`$ and companion mass $`\mu`$,

```math
h=f(s)=E^2-\frac{2E\,(s+m^2-\mu^2)\,Q_0}{s}+\frac{4m^2Q_0^2}{s},\qquad Q_0=\frac{E^2+s-m_s^2}{2E}, \tag{3}
```

and for a pion of real momentum and energy $`\omega`$,

```math
h=(E-2\omega)^2 . \tag{4}
```

Configuration (1) attains the bound (2). In a three-body state $`m\le\omega<E-M`$, so (4) is below $`(M+m)^2`$ when $`E<M+3m`$. The remaining condition is

```math
f(s)<(M+m)^2 . \tag{5}
```

**Pion spectator** ($`m_s=m`$, $`\mu=M`$). Condition (5) is $`s>\sigma^*(E)`$, the positive root of

```math
(E^2-m^2)\,\sigma^2+m\left[(2M-m)E^2+2m^3\right]\sigma-(E^2-m^2)(M^2E^2-m^4)=0 . \tag{6}
```

At $`m=0.2`$, $`\sigma_{\min}(E)<\sigma^*(E)<(M+m)^2`$ for all $`1.255\le E<1.6`$. The largest difference is $`\sigma^*-\sigma_{\min}=2.02\,M_\pi^2`$, at $`E=1.43`$.

**Nucleon spectator** ($`m_s=M`$, $`\mu=m`$). Condition (5) is $`s>\tau^*(E)`$, the positive root of

```math
(E^2-m^2)\,\tau^2+m\left[(2M+m)E^2-2m(E^2-M^2)\right]\tau-m^2(E^2-M^2)^2=0 . \tag{7}
```

HRS find no new constraint for this spectator and keep $`\sigma_N^{\min}=0`$. The threshold in $`W^2`$ does give one: $`\tau^*`$ grows from $`1.06\,M_\pi^2`$ at $`E=1.4`$ to $`2.02\,M_\pi^2`$ at $`E=1.6`$, below the $`\pi\pi`$ threshold $`4M_\pi^2`$.

**The constraint of HRS follows from (5).** If $`f\le(M+m)^2`$, then $`4E\,eU_0\ge E^2+4m^2U_0^2-(M+m)^2`$, and with $`U_0\ge1`$ and $`E<M+3m`$

```math
\mathrm{Re}(P-r)^2=E^2-2E\,eU_0+m^2\le\tfrac12\left[E^2+(M+m)^2\right]-m^2<(M+2m)^2 .
```

## 4. After partial-wave projection

The quantization condition uses the kernel projected on the directions $`\mathbf n,\mathbf n'`$. For opposite spectators the maximum in section 3 is reached at two isolated points in these four angles, $`\mathbf n=\mathbf n'=\pm\hat{\mathbf p}`$. Each turns the square root into $`(s-\sigma^*)^{1/2+4/2}=(s-\sigma^*)^{5/2}`$, which is weaker but not analytic, and in the S wave the two terms add. `scripts/projection.py` integrates $`\sqrt{(M+m)^2-W^2}`$ over both directions at $`E=1.5`$, $`s=s'`$, $`\mathbf p'=-\mathbf p`$. The fourth derivative should diverge as $`(s-\sigma^*)^{-3/2}`$; the local exponent found is 1.70, 1.62, 1.57, 1.54 as $`s-\sigma^*`$ is halved from 0.008 to 0.001.

## 5. A cutoff that removes this threshold

The bound (2) averages the two sides, so (5) is sufficient for each pair of masses and also necessary for a cutoff common to the initial and final states, since (1) has $`s=s'`$.

For the example of the problem, let the cutoff functions vanish at

```math
\sigma_\pi^{\min}(E)=\max\{\sigma_{\min}(E),\,\sigma^*(E)\},\qquad \sigma_N^{\min}(E)=\tau^*(E).
```

$`\sigma^*`$ is always below $`(M+m)^2`$, so the elastic region stays uncut. The price is a narrower switching interval: at $`E=1.6`$ it shrinks from $`0.48`$ to $`0.34\,M_\pi^2`$.

On this domain no $`N\pi\pi\pi`$ normal threshold is reached. To see which ones exist, let some external lines pass straight through the cut and let $`X`$ be the remaining particles. Baryon number, connectedness and G parity (no vertex with an odd number of pions and no nucleon) leave three cases with a possible singularity:

- $`X=N\pi\pi`$, invariant $`(P-r)^2`$ or $`(P-r')^2`$, excluded by the last inequality of section 3;
- $`X=N\pi`$, invariant $`W^2`$, excluded by (2) and (5);
- $`X=N`$, the tree-level pole $`(p_N'-r)^2=M^2`$ and its time reverse. A random-start minimisation of the distance to the pole at seven energies from 1.242 to 1.59 does not reach it: the smallest $`|p_N'\cdot r-m^2/2|`$ found is $`8\times10^{-4}`$ at $`E=1.242`$, $`4\times10^{-3}`$ at $`1.26`$ and $`0.02`$ at $`1.3`$ (`scripts/pole.py`).

**Not shown:** that no other Landau singularity (triangle, box, higher loops, or thresholds in crossed channels such as $`(r-r')^2`$) lies in this domain, and the numerical size of the effect in an actual spectrum.

## 6. What is checked by Lean

`lean/` (Lean 4.33.1, Mathlib v4.33.1, no `sorry`, standard axioms only) proves the kinematics, starting from complex on-shell four-vectors:

| Statement | Theorem |
|---|---|
| For $`1.255\le E<1.6`$ there are initial and final states in the kept region with $`W^2=(M+m)^2`$ exactly | `cutoff_fails` |
| Bound (2), and that it is attained | `re_Wsq_le`, `re_Wsq_le_real`, `attained` |
| (5) is equivalent to the quadratic inequalities behind (6) and (7) | `f_lt_iff_pion`, `f_lt_iff_nucleon` |
| Under (5), with at least one pion from a subthreshold pair, $`\mathrm{Re}\,W^2<(M+m)^2`$; and $`\mathrm{Re}(P-r)^2<(M+2m)^2`$ | `corrected_sub`, `corrected_real`, `one_pion_constraint` |

The diagrammatic statements (sections 1 and 2, the classification in section 5) and the projection in section 4 are not formalized.
