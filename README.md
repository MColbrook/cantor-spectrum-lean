# Cantor Spectrum Near the Bottom and a Spectral Half-Line for Bohr Almost-Periodic Schrödinger Operators in Lean

**Matthew J. Colbrook**

Can a continuum Schrödinger operator with a Bohr almost-periodic potential have Cantor spectrum near its minimum and a half-line of spectrum at higher energies? This Lean formalization proves Colbrook's affirmative answer to Question 4 of Damanik, Fillman and Gorodetski in every dimension $d\ge 2$. [Colbrook's paper](https://doi.org/10.5281/zenodo.24412674) · [Damanik, Fillman and Gorodetski, §6, Question 4](https://doi.org/10.1016/j.jfa.2020.108911)

For every $\eta>0$ and $0<\varepsilon<1$, the construction gives a bounded continuous real potential $V$ on $\mathbb R^d$ with $\lVert V\rVert_\infty<\eta$. The operator $H_V=-\Delta+V$ in $L^2(\mathbb R^d)$, with domain $H^2(\mathbb R^d)$, has purely absolutely continuous spectrum

$$
\sigma(H_V)= C\cup[1,\infty).
$$

Here $C\subseteq[0,1]$ is a compact, perfect, nowhere dense set containing 0 and 1, with Lebesgue measure greater than $1-\varepsilon$. For every $x\in C$ and $0<r\le1$, its intersection with $(x-r,x+r)$ has measure at least $7r/32$. The potential has the separated form $V(x)=\sum_{j=1}^{d-1}u(x_j)+w(x_d)$, with the same limit-periodic $u$ in the first $d-1$ coordinates and a Bohr almost-periodic $w$ in the last one.

## The six results

The declarations below belong to the namespace `CantorPaper`. [Challenge.lean](Challenge.lean) gives their statements. [Solution.lean](Solution.lean) supplies the proofs using the [Cantor library](Cantor/).

| Paper | Mathematical statement | Lean declaration |
|---|---|---|
| Theorem 1.1 | A separated potential in every dimension $d\ge2$ gives the spectrum and spectral type above, with simultaneous strict bounds on the potential norm and the missing measure. | `cantor_spectrum_and_half_line` |
| Proposition 2.1 | An arbitrarily small one-dimensional limit-periodic potential has spectral minimum zero. Its spectrum in $[0,1]$ has covers of at most $cT_n$ intervals of length $2\exp(-\sqrt{T_n})$ along a sequence $T_n\to\infty$. | `thin_limit_periodic_spectrum` |
| Theorem 3.1 | Suppose a nonempty compact $D$ has covers by $M_j$ intervals of lengths $\rho_j\to0$, with $\log^2(M_j+1)=o(\log(1/\rho_j))$. There is a Cantor set $B\subseteq[0,1]$ containing both endpoints, of measure arbitrarily close to one, such that $D+B$ is nowhere dense. For $x\in B$ and $0<r\le1$, the measure of $B\cap(x-r,x+r)$ is at least $7r/16$. | `homogeneous_cantor_nowhere_dense_sum` |
| Lemma 3.2 | At most $M$ open intervals of length at most $\delta$ can be covered by at most $M$ disjoint open intervals. The distance between two output intervals is at least $\tau$ times the shorter length, and the total length is at most $\delta M^{\log_2(\tau+2)}$ for $\tau\ge1$. | `interval_merging` |
| Proposition 4.1 | A closed homogeneous set with minimum zero, unbounded above and with summable gap lengths, is the spectrum of a one-dimensional Bohr almost-periodic potential. The spectral type is purely absolutely continuous and the potential norm is bounded by the total gap length. This includes empty, finite and infinite gap families. | `inverse_spectral_realization` |
| Lemma 4.2 | For a nonempty finite family of self-adjoint operators bounded below, the spectrum of the closed tensor sum is the exact Minkowski sum. Pure absolute continuity of any one factor suffices for the tensor sum to have that spectral type. | `finite_tensor_spectrum`, `finite_tensor_pureAC` |

## Other statements in the comparison

| Lean declarations | What they establish |
|---|---|
| `schrodinger`, `schrodinger_domain`, `schrodinger_weak_graph`, `schrodinger_isSelfAdjoint` | Specify the continuum operator on complex $L^2$, identify its domain with $H^2$, characterize its entire graph by testing the differential equation against Schwartz functions, and prove self-adjointness. |
| `closedTensorSum`, `closedTensorSum_graph`, `closedTensorSum_isSelfAdjoint`, `closedTensorSum_lowerBound` | Identify the tensor sum with the closure of the algebraic graph, establish self-adjointness and show that lower bounds for the two factors add. |
| `sharp_periodic_band_count`, `exponentially_thin_periodic_approximation` | For $R\ge0$, a bounded continuous real potential of period $T>0$ has at most $1+(T/\pi)\sqrt{R+\lVert V\rVert_\infty}$ Floquet bands meeting $[-R,R]$. Fix $R>1$ and a tolerance $\delta>0$. For every sufficiently large integer $N$, there is a potential of period $NT$ within $\delta$ in uniform norm whose spectrum in that window has Lebesgue measure at most $\exp(-\sqrt{NT})$. |
| `large_compact_nowhereDense_sum_of_null` | For compact null $D$, there exists a compact $B\subseteq[0,1]$ with measure arbitrarily close to one for which $D+B$ is nowhere dense. |
| `halfLine_sum_identity`, `clipped_sum_density`, `perfect_of_local_density`, `geometric_assembly`, `halfLine_extension_density` | Split the spectral sum into its part in $[0,1]$ and a half-line. Intersecting the sum with $[0,1]$ retains at least half the input density constant. Positive local density on a closed set gives perfectness. These facts produce the claimed $C$, and adjoining the half-line to $B$ extends its density bound to every positive radius. |
| `trace_term_bound`, `trace_tsum_bound`, `trace_uniform_norm_bound` | A divisor point in a closed gap contributes at most the gap's length in absolute value. Summing bounds the trace series. Its almost-everywhere identification with a continuous potential gives the same uniform norm bound everywhere. |
| `stage_ratio_hasSum`, `stage_ratio_tsum`, `small_radius_density_arithmetic`, `half_radius_density_arithmetic`, `clipped_density_arithmetic` | Prove convergence and the exact sum $1/16$ for the stage losses, then compute the successive density factors $7/8$, $7/16$ and $7/32$. |
| `potential_norm_budget` | With $k=d-1>0$, bounds strictly below $\eta/(2k)$ and $\eta/2$ for the two coordinate potentials give $\lVert V\rVert_\infty<\eta$. |

The paper uses the periodic approximation of Damanik, Fillman and Lukic and inverse spectral results of Sodin and Yuditskii and of Gesztesy and Yuditskii. The Lean development proves the periodic approximation and inverse realization needed here, then identifies the separated operator with the tensor sum. The broader classification of reflectionless operators, historical claims and bibliography are outside the verified scope. The [claim inventory](reviews/statement_inventory.md) and [mapping to Lean](reviews/full-paper-claim-mapping.md) give the assumptions, constants, conclusions and source locations. [Attribution and proof reuse](ATTRIBUTION.md) identifies the mathematical sources and the Lean results used from Mathlib, Tau Ceti and other credited contributors.

## Checking the proofs

Use the [pinned Lean toolchain](lean-toolchain), `leanprover/lean4:v4.37.0-rc1`, with Lake 5.0.0 and the ten Git revisions in the [Lake manifest](lake-manifest.json). The comparison runs on Linux with Python 3 and bubblewrap (`bwrap`). From the repository root, run

```sh
lake build Challenge Solution Cantor.MainAssembly.TransitionCorollary
lake env lean Solution.lean
python3 scripts/audit_sources.py
bash scripts/verify-comparator.sh
```

The [Comparator configuration](comparator.json) selects 30 theorems and two definitions constrained by their operator graphs. The 32 specification holes occur in the separate Challenge. The solution uses no proof holes or custom axioms. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Numerical bounds use exact proof-producing tactics, including `norm_num`, `ring` and `linarith`.

The [verification record](verification/RESULTS.md) gives the checking commands, output, axiom reports, and the scope of the Lean, NanoDa and con-ron checks. The [transition-energy and constant-shift corollaries](Cantor/MainAssembly/TransitionCorollary.lean) have separate Lean checks. A constant shift by $a$ translates the spectral minimum and transition together and gives the norm allowance $\eta+|a|$.

## Authorship and review

Matthew J. Colbrook, the sole author of the paper, checked that the Lean statements in `Challenge.lean` express the mathematical results of the paper. Codex AI agents wrote the Lean development and carried out separate reviews of statement fidelity, proof correctness and clarity. The author's declaration and the scope of each review are recorded in the [submission metadata](formalization.yaml) and [review account](reviews/REVIEW.md).

The repository is licensed under [Apache-2.0](LICENSE).
