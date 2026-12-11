# Manuscript claim inventory

This inventory records the definitions, assumptions, domains, constants and conclusions used in the paper. A separate Codex AI reviewer (`statement_audit`) read the manuscript without inspecting the Lean implementation. The 77 row identifiers are shared with the [Lean claim mapping](full-paper-claim-mapping.md).

Line numbers refer to the author's TeX source dated 21 November 2026, SHA-256 `a3eba067b87d645b07fe9647e4e2f61f707b912467e95b409fc97d5256758a56`. The paper is identified by its DOI. [Matthew J. Colbrook, *Cantor spectrum near the bottom and a spectral half-line for Bohr almost-periodic Schrödinger operators*](https://doi.org/10.5281/zenodo.24412674).

## Definitions and conventions

| ID | Source lines | Claim, hypotheses and conclusion |
|---|---|---|
| D01 | 54–58 | For each bounded continuous **real** potential `V : ℝᵈ → ℝ`, `H_V = -Δ + V` is the continuum Schrödinger operator with domain `H²(ℝᵈ)` in `L²(ℝᵈ)`. Multiplication by `V` is meant. |
| D02 | 59, 14 | `‖·‖∞` is the uniform norm. |
| D03 | 60–62 | `V ∈ AP(ℝᵈ)` means: for **every** real `δ > 0`, the translations `τ ∈ ℝᵈ` with `‖V(·+τ)-V‖∞ < δ` form a relatively dense subset of `ℝᵈ`. Relative density requires one finite uniform radius, allowed to depend on `δ`, meeting every translated ball/cube. |
| D04 | 63–64 | `LP(ℝ)` consists of uniform limits of continuous periodic functions on `ℝ`. A periodic approximant has a positive period; period zero is not an adequate witness. The inclusion `LP(ℝ) ⊆ AP(ℝ)` is used. |
| D05 | 64–65 | A Cantor set means nonempty, compact, perfect, and nowhere dense as a subset of `ℝ`. Positive measure is allowed and required for the constructed examples. Perfect means closed with no isolated points. |
| D06 | 65–73, (1.1) | A homogeneous set `F` is closed with positive diameter and admits some `κ > 0` such that `Leb(F ∩ (x-r,x+r)) ≥ κr` for every `x ∈ F` and every `0 < r ≤ diam F`. For an unbounded `F`, all finite positive real radii are required. Lebesgue measure is meant throughout. |
| D07 | 129–130 | `A+B = {a+b : a∈A, b∈B}` is set addition. `kA` is the sum of `k` copies, distinct from scalar dilation `{ka : a∈A}`. The paper's `ℕ` is `{1,2,…}`. A Lean natural parameter therefore needs positivity where required. |
| D08 | 131–132 | `h_q = -d²/dx² + q` on `H²(ℝ) ⊂ L²(ℝ)`, for bounded continuous real `q`. Its real self-adjoint spectrum is the spectrum used in all subsequent set formulas. |
| D09 | 68–73, 202–345 | `\|S\|` is Lebesgue measure; `\|G\|` for an interval is its length. `dist(G,G')` is the infimum of pairwise distances, not Hausdorff distance; it is zero for touching intervals. Closedness of a compact Minkowski sum is used to turn empty interior into nowhere density. |
| D10 | 218–220, 244 | `log` is the natural logarithm in (3.1); `log₂` is base two. `M_j` is positive, so `log(M_j+1)>0`. Real powers `M^p` have positive bases. Limits in `j,n` are along natural indices tending to infinity. |

## The main theorem and changes of energy

| ID | Source lines | Claim, hypotheses and conclusion |
|---|---|---|
| M01 | 75–88, Theorem 1.1 | **For every** integer `d≥2`, real `η>0`, and real `ε` with `0<ε<1`, there exist a bounded continuous real `V : ℝᵈ→ℝ`, real functions `u,w : ℝ→ℝ`, and `C ⊆ ℝ` satisfying all conclusions M02–M07 simultaneously. `u,w,C,V` may depend on all three input parameters. |
| M02 | 76–77 | `V ∈ AP(ℝᵈ)` and the strict uniform bound `‖V‖∞ < η`. |
| M03 | 79–80 | The **entire** spectrum is exactly `σ(H_V)=C∪[1,∞)`. This includes absence of negative spectrum, minimum zero, absence of extra low-energy spectral points, and a genuine complete half-line starting at one. |
| M04 | 80 | `0∈C`, `1∈C`, and `C⊆[0,1]`; neither endpoint can be dropped. |
| M05 | 80 | Strict measure bound `Leb(C)>1-ε`, equivalently `Leb([0,1] \ C)<ε` given the other conclusions. Small norm and small missing measure are simultaneous. |
| M06 | 82–83 | `C` is homogeneous in D06 and is a Cantor set in D05. `H_V` has **purely absolutely continuous** spectrum, including on `C`; merely having an absolutely continuous spectral component or a half-line in the AC spectrum is weaker. |
| M07 | 84–86, (1.2) | For every `x=(x₁,…,x_d)`, `V(x)=Σ_{j=1}^{d-1}u(x_j)+w(x_d)`, with the **same** `u∈LP(ℝ)` in all first `d-1` coordinates and `w∈AP(ℝ)`. The displayed sum is an equality of potentials. |
| M08 | 90–95 | For every real `L>0`, let `V_L(x)=L V(√L x)`. Then `σ(H_{V_L})={Lλ:λ∈C}∪[L,∞)` and `‖V_L‖∞=L‖V‖∞`, by unitary dilation. Scalar dilation of `C` here differs from D07's repeated sum notation. |
| M09 | 96–98 | Applying Theorem 1.1 with bound `η/L` gives `‖V_L‖∞<η` at prescribed transition `L>0`. Adding a real constant `a` to the potential translates **both** spectral minimum and transition by `a`. These operations preserve Bohr almost periodicity and pure absolute continuity. |

## Thin limit-periodic spectra

| ID | Source lines | Claim, hypotheses and conclusion |
|---|---|---|
| T01 | 143–149, Proposition 2.1 | For **every** real `α>0`, there exists real `u∈LP(ℝ)` with `‖u‖∞<α` and `min σ(h_u)=0`. Put `K=σ(h_u)∩[0,1]`. There exist one real `c>0` and a sequence of positive real scales `T_n→∞` (periods of the approximants in the proof) such that, for each index `n`, `K` is covered by at most `cT_n` intervals, each of length `2 exp(-√T_n)`. The integer cardinality inequality can be represented as `N_n≤cT_n`. The same `c` works for all `n`. |
| T02 | 152–155 | Imported periodic band-count bound: for continuous real `T`-periodic `q`, `T>0`, `R>0`, at most `1+(T/π)√(R+‖q‖∞)` spectral bands meet `[-R,R]`. Citation: Damanik–Fillman–Lukic 2017, Lemma 2.3. This is an analytical theorem to prove/reuse, not a definitional fact. |
| T03 | 155–162 | Imported approximation lemma: for each such `q`, `R>1`, `ε>0`, and every sufficiently large integer `N`, there is continuous real `NT`-periodic `q̃` with `‖q̃-q‖∞<ε` and `Leb(σ(h_q̃)∩[-R,R])≤exp(-√(NT))`. Citation: DFL17 Lemma 3.1, specialized to coupling one. |
| T04 | 164–165 | Set `a=min(α/3,1/4)>0`, `q₀=0`, `T₀=1`, `e₁=a/2`. These values guarantee the later `1/4` window and strict `α` bound. |
| T05 | 165–172 | At stage `n≥1`, choose `q_n` with period `T_n`, an integer multiple of `T_{n-1}`, `T_n≥2T_{n-1}`, `‖q_n-q_{n-1}‖∞<e_n`, and `Leb(σ(h_q_n)∩[-3,3])≤δ_n`, where `δ_n=exp(-√T_n)>0`. In particular `T_n≥2ⁿ` and `δ_n<1`. |
| T06 | 173–174 | Define `e_{n+1}=min(e_n/2,δ_n/4)>0`. Then `e_n≤2^{-n}a`, and `q_n` converges uniformly to limit-periodic `q` with the **strict** bound `‖q‖∞<a`. To justify strictness of the infinite sum bound, one strict increment can be kept separately; replacing all increments by weak bounds alone gives only `≤a`. |
| T07 | 175–178 | Tail estimate `‖q-q_n‖∞≤2e_{n+1}≤δ_n/2`. This is a uniform-in-space bound. |
| T08 | 179–181 | With `m=inf σ(h_q)`, the variational principle yields `\|m\|≤‖q‖∞`. Spectral closedness and lower boundedness make `m` an attained minimum. For `u=q-m`, spectrum shifts by `-m`, `min σ(h_u)=0`, and `‖u‖∞≤2‖q‖∞<α`. LP is preserved by subtracting a constant. |
| T09 | 183–186 | `K+m⊆[-1/4,5/4]`. The bounded self-adjoint perturbation estimate puts each point of `K+m` within `δ_n/2` of `σ(h_q_n)`; a nearest or sufficiently close spectral point lies in `[-3,3]` since `δ_n<1`. |
| T10 | 186–190 | Uniform boundedness of `q_n` and `T_n≥1` turn T02 at `R=3` into a single `cT_n` band-count bound. Each interval component of `σ(h_q_n)∩[-3,3]` has length at most `δ_n` because total measure is at most `δ_n`. Enlarging both ends by `δ_n/2` produces length at most `2δ_n`; translating by `-m` covers `K`. Degenerate components are allowed before enlargement. |
| T11 | 193–195 | For each **fixed positive integer** `k`, the repeated sum `kK` is covered by at most `M_n=⌈cT_n⌉^k` intervals of length at most `ρ_n=2k exp(-√T_n)`, by enumerating all `k`-tuples of intervals. This does not assume that different tuples yield distinct intervals. |
| T12 | 195–198 | After dropping finitely many indices, `0<ρ_n<1` and `log(1/ρ_n)/(log(M_n+1))²→∞`. The exact numerator is `√T_n-log(2k)`; for fixed `k`, `(log(M_n+1))²=O_k((log T_n)²)`. Thus the actual hypothesis of Theorem 3.1 holds, not merely zero lower box dimension. |

## Construction of the homogeneous Cantor set

| ID | Source lines | Claim, hypotheses and conclusion |
|---|---|---|
| G01 | 214–221, Theorem 3.1 / (3.1) | `D⊆ℝ` is **nonempty and compact**. For every `j`, it admits a cover by at most positive-integer `M_j` intervals of length at most `ρ_j`, where `0<ρ_j<1`; the ratio `log(1/ρ_j)/(log(M_j+1))²` tends to `+∞`. No location restriction on `D` is assumed. |
| G02 | 222–223 | For every real `γ` with `0<γ<1`, there exists **compact** `B⊆[0,1]`, with `0,1∈B` and strict `Leb(B)>1-γ`. |
| G03 | 223 | The whole Minkowski sum `D+B` is nowhere dense in `ℝ`. A conclusion just about `B`, or `(D+B)∩[0,1]`, is weaker. |
| G04 | 224–227, (3.2) | For **every** `x∈B` and every real radius `0<r≤1`, `Leb(B∩(x-r,x+r))≥(7/16)r`. The constant is universal: it does not depend on `D,γ,x,r`. |
| G05 | 228 | Consequently `B` is homogeneous and is a Cantor set. Endpoints imply diameter exactly one; G04 excludes isolated points; compactness and G03 with nonempty `D` imply nowhere density of `B`. |
| G06 | 202–208 | For a nonempty compact null `D`, removing an open cover of the union of `t_n-D` (for a dense countable selection of targets `t_n`) from `[0,1]` can keep arbitrarily large measure and make `D+B` nowhere dense, without ensuring homogeneity. Countable unions and translates of null sets are null; compactness of `B` is needed for closedness of `D+B`. |
| G07 | 270–274 | Enumerate **all** nonempty bounded open rational-endpoint intervals `(J_n)_{n≥1}`. Start `B₀=[0,1]`; construct decreasing compact `B_n`, each a finite union of nondegenerate closed intervals, and `t_n∈J_n` with `t_n∉D+B_n`. |
| G08 | 276–279 | At a stage let `P` be the finite, nonempty set of component endpoints of `B_{n-1}`. The covering hypothesis implies `M_jρ_j→0`, hence `Leb(D)=0`, hence `Leb(D+P)=0`. A nonempty open `J_n` therefore contains `t_n∉D+P`. `T=t_n-D` is nonempty compact, disjoint from `P`, and `h=dist(T,P)>0`. |
| G09 | 280–289 | For a candidate cover use `τ=2^{n+4}M_j`, `p=log₂(τ+2)`, `L=2ρ_j M_j^p`. For fixed `n`, `log((1+τ)L)≤log(2ρ_j)+O_n((log(M_j+1))²)`. The hypothesis lets one choose `j` with **both strict inequalities** `(1+τ)L<h` and `L<γ2^{-n}`. Denote selected `M_j,τ` by `m_n,τ_n`. No boundedness of `M_j` is assumed. |
| G10 | 291–296 | Reflect/translate the selected `D` cover to cover `T`; enlarge to open intervals of length at most `2ρ_j`; retain exactly those meeting `T∩B_{n-1}`. Apply Lemma 3.2. The resulting `𝒢_n` covers `T∩B_{n-1}`, has at most `m_n` members, total length at most `L`, and every resulting member meets `T∩B_{n-1}` because it contains a retained original interval. If that intersection is empty, use empty `𝒢_n`. |
| G11 | 298–302 | Every `G∈𝒢_n` has length at most `L`, and `dist(G,P)≥h-L>τ_n L≥τ_n\|G\|`. This shows no new gap crosses or touches an old endpoint. |
| G12 | 303–310, (3.6) | Every new gap lies strictly inside one component of `B_{n-1}`. For **each** earlier gap or exterior interval `G'`, including `(-∞,0)` and `(1,∞)`, `dist(G,G')≥τ_n\|G\|`. New gaps within stage `n` satisfy L02 with `τ_n`. This is one-sided in generation: the right-hand side uses the **new** gap length. |
| G13 | 311–314 | `B_n=B_{n-1}\⋃𝒢_n` is again a finite union of nondegenerate closed intervals and retains every previous endpoint. Deletions cover `T∩B_{n-1}`, giving `t_n∉D+B_n`. The count bound on new gaps and their separation justify the invariant, not compactness alone. |
| G14 | 316–320 | `B=⋂_{n≥0}B_n` is compact, nonempty, and contains `0,1`. All gaps are disjoint across generations. Total removed length is **strictly** less than `Σ_{n≥1}γ2^{-n}=γ`, so `Leb(B)>1-γ`. `D+B` is compact and omits `t_n` for every `n`; those omissions meet every nonempty open interval, hence the sum is nowhere dense. |
| G15 | 322–326 | For `x∈B`, `0<r≤1/2`, and `I=(x-r,x+r)⊆[0,1]`, if a gap meets `I`, choose the first such stage `n_*` and a longest gap `G_*` among that stage's gaps meeting `I`. Since `x∉G_*`, `Leb(I∩G_*)≤r`. Finite nonempty families guarantee the longest-gap choice. |
| G16 | 326–330 | Every other gap `G∈𝒢_{n_*}` meeting `I` satisfies `τ_{n_*}\|G\|≤dist(G,G_*)≤2r`, since `\|G\|≤\|G_*\|`. Every later-stage gap meeting `I` satisfies `τ_n\|G\|≤dist(G,G_*)≤2r` by G12. Earlier-stage gaps do not meet `I` by minimality. |
| G17 | 331–335, (3.7) | Since `m_n/τ_n=2^{-n-4}` and `Σ_{n≥1}2^{-n-4}=1/16`, the measure removed apart from `G_*` is at most `2r/16`. Hence `Leb(B∩I)≥2r-r-2rΣ m_n/τ_n=(7/8)r`. If no gap meets `I`, its measure in `B` is `2r`. The `n≥1` convention is essential for the exact geometric series. |
| G18 | 337–341 | If `I` extends beyond `[0,1]` and `r≤1/2`, it meets at most one exterior interval and loses length at most `r` there. Apply G12 with that exterior interval to bound **every** bounded gap meeting `I` by `2r/τ_n`; this gives the same `7r/8` bound. |
| G19 | 341–345 | For `1/2<r≤1`, monotonicity in radius and G17/G18 at `1/2` give `Leb(B∩(x-r,x+r))≥7/16≥7r/16`; for smaller radii `7r/8≥7r/16`. The positive local lower bound excludes isolated points. For any `d₀∈D`, the translate `d₀+B⊆D+B`; a subset of a nowhere dense closed set is nowhere dense, and translation preserves this property. |

## Interval merging

| ID | Source lines | Claim, hypotheses and conclusion |
|---|---|---|
| L01 | 234–246, Lemma 3.2 | Let positive integer `M`, real `δ>0`, real `τ≥1`, and a finite family of at most `M` bounded open intervals, each length at most `δ`. There exists a family `𝒢` of at most `M` **pairwise disjoint bounded open intervals**, such that each original interval is contained in a member, and each member contains an original interval. Empty input is permitted; then output must be empty by the latter condition. The endpoint formulation uses nonempty open intervals. The [statement comparison](statement-comparison.md) also explains the convention allowing empty intervals as family members. |
| L02 | 240–242, (3.3) | Every two distinct members satisfy `dist(G,G')≥τ min(\|G\|,\|G'\|)`. Distinctness matters: the same interval cannot satisfy this with positive length. |
| L03 | 243–244, (3.4) | With the specific real exponent `p=log₂(τ+2)>1`, `Σ_{G∈𝒢}\|G\|≤δ M^p`. |
| L04 | 249–252 | Initial components of the union carry positive integer weights equal to the number of original intervals contained in them. Weights sum to the original cardinality; a component of weight `m` has length at most `δm≤δm^p`. Components are finite in number. |
| L05 | 254–263 | If two intervals violate L02, replace both and every intervening interval by their open convex hull. For the outer weights denoted `a≥b>0`, their distance is at most `τδb^p`; hull length is at most `δ(a^p+(τ+1)b^p)≤δ(a+b)^p`. Full hull weight may exceed `a+b`, which preserves the invariant. |
| L06 | 262–263 | For `p=log₂(τ+2)` and every `s≥1`, `(s+1)^p-s^p≥2^p-1=τ+1`. For `a≥b>0`, multiplying by `b^p` yields L05. This is a real-power convexity/monotonicity fact, not merely rational arithmetic. |
| L07 | 264–266 | Each merge strictly reduces interval count, so the finite procedure terminates. Final weights sum to at most `M`; `Σ m_G^p≤(Σm_G)^p≤M^p` gives L03. Both covering directions survive every merge. |

## Inverse spectral realization

| ID | Source lines | Claim, hypotheses and conclusion |
|---|---|---|
| I01 | 355–364, Proposition 4.1 | `E⊆ℝ` is closed, unbounded above, homogeneous in the all-finite-radius sense, with attained minimum zero. Let `(a_j,b_j)`, `j∈J`, be **all connected components** of `(0,∞)\E`. They are bounded open intervals with endpoints in `E`; their (countable) total length is finite. Then there exists a bounded continuous real `w∈AP(ℝ)` whose actual operator `h_w` has **purely** absolutely continuous spectrum equal to `E`, and `‖w‖∞≤Σ_j(b_j-a_j)`. No regularity or arithmetic conditions on gap spacing/frequencies are added in the statement. |
| I02 | 367–371 | Imported SY95 Definition 1.2 / Theorem 1.8: under the stated homogeneous finite-gap-length hypotheses, the parametrization of reflectionless operators by Dirichlet divisors is onto the divisor torus. Choosing endpoint data `μ_j(0)=a_j` for all gaps yields a reflectionless potential with spectrum `E`. The coverage table identifies the construction used for this existence step. |
| I03 | 371–374 | Imported GY06 Theorems 2.5 and 3.4 give a continuous Bohr almost-periodic representative and pure absolute continuity for this reflectionless potential. |
| I04 | 373–379 | Imported trace formula GY06 (2.46)–(2.48): for almost every real `x`, `w(x)=Σ_j(a_j+b_j-2μ_j(x))`, with `μ_j(x)∈[a_j,b_j]`. Then each term has absolute value at most `b_j-a_j`, so the series is absolutely dominated by the total gap length. |
| I05 | 378–380, (4.1) | The term estimate and summability give the bound almost everywhere; continuity of the chosen representative upgrades it to **every** `x`, hence the uniform norm bound. A merely almost-everywhere bound is not the literal asserted uniform bound until this step is proved. |

## Finite tensor sums

| ID | Source lines | Claim, hypotheses and conclusion |
|---|---|---|
| O01 | 386–394, Lemma 4.2 | For a finite positive number `d` of Hilbert spaces and lower-bounded self-adjoint operators `h_j`, let `H` be their **self-adjoint tensor sum** on the completed Hilbert tensor product. Then `σ(H)=σ(h₁)+⋯+σ(h_d)` with no closure added to the right. If **at least one** factor has purely AC spectrum, `H` has purely AC spectrum. Operators can be unbounded; proving a bounded-operator analogue alone is insufficient. |
| O02 | 397–400 | The finite Minkowski sum of closed factor spectra is closed because each is bounded below: convergent sums uniformly bound every individual coordinate above, allowing a common convergent subsequence. Lower bounds are essential to this step. |
| O03 | 400–405 | The spectral theorem gives `σ(H)⊆Σσ(h_j)`. For each choice of real `λ_j∈σ(h_j)`, choose unit approximate eigenvectors in operator domains; their tensor residual at `Σλ_j` has norm at most the sum of residual norms, giving reverse inclusion. Domain inclusion of pure tensors is required. |
| O04 | 407–413 | On pure tensors the scalar spectral measure is the convolution of the factor scalar spectral measures. One AC factor gives zero measure to each translate of a Lebesgue-null Borel set; Fubini gives zero convolution mass. Spectral projections then annihilate pure tensors, hence their dense linear span, hence the whole space. This establishes **pure** AC, rather than just an AC summand. |

## Assembly of the multidimensional potential

| ID | Source lines | Claim, hypotheses and conclusion |
|---|---|---|
| A01 | 416–420 | Put `k=d-1≥1`; use Proposition 2.1 with `α=η/(2k)>0`. Obtain `u` with `‖u‖∞<η/(2k)`. Let `A=σ(h_u)`, `K=A∩[0,1]`, `D=kK`. Then `A⊆[0,∞)`, `0∈A,K,D`; `K,D` are nonempty compact, and T11–T12 supply G01's covers. |
| A02 | 422–424 | Choose **one** `γ` with `0<γ<min(ε,η/2)` (also `γ<1` follows from `ε<1`). Apply Theorem 3.1 to this `D,γ` to get `B` with all G02–G05 conclusions. |
| A03 | 425–431 | Set `E=B∪[1,∞)` and `κ=7/16`. `E` is closed, unbounded above, minimum zero, and homogeneous for **all** finite radii: for `x∈B`, `r≤1`, use G04; for `r>1`, the interval contains `B` and a disjoint half-line segment of length at least `r-1`, giving mass at least `κ+r-1≥κr`; for `x≥1`, the interval `(x,x+r)` already contributes `r`. The estimate `Leb(B)≥κ` comes from G04 at radius one. |
| A04 | 431–434 | All gaps of `E` lie in `(0,1)` and have total length `1-Leb(B)<γ`. Proposition 4.1 then gives real `w∈AP(ℝ)` with **strict** `‖w‖∞<γ`, `σ(h_w)=E`, and purely AC spectrum. |
| A05 | 436–440 | Define `V` by M07. Finite sums of coordinate pullbacks preserve real continuity and boundedness, with `‖V‖∞≤k‖u‖∞+‖w‖∞<η`. For each `δ>0`, the Cartesian product of coordinate `(δ/d)`-almost-period sets is relatively dense in `ℝᵈ`; its translations change `V` by strictly less than `δ`. Thus `V∈AP(ℝᵈ)`. |
| A06 | 442–447 | Identify `L²(ℝᵈ)` with the completed tensor product of `d` copies of `L²(ℝ)`. Fourier transformation identifies the tensor sum of free 1D Laplacians with `-Δ` on **exactly** `H²(ℝᵈ)`. Bounded coordinate potentials then identify `H_V` with the tensor sum of `k` copies of `h_u` and one `h_w`. Apply O01 to obtain pure AC and `σ(H_V)=kA+E`. |
| A07 | 447–452 | `0∈A` implies `[1,∞)⊆kA+E`; nonnegativity of all summands implies any sum ≤1 uses points of `K` and of `B` (the only possible endpoint from the half-line is `1∈B`). Therefore `C=σ(H_V)∩[0,1]=(D+B)∩[0,1]`, and the full spectrum is `C∪[1,∞)`. |
| A08 | 453–454 | `C` is compact and nowhere dense by compactness of `D+B`, G03, and intersection with a closed interval. Since `0∈D`, `B⊆C`; hence `0,1∈C`, `C⊆[0,1]`, and `Leb(C)≥Leb(B)>1-γ>1-ε`. |
| A09 | 456–461 | For `c=a+b∈C` with `a∈D⊆[0,∞)`, `b∈B`, and `0<r≤1`, if `c≤1-r/2` then `a+(B∩(b-r/2,b+r/2))⊆C∩(c-r,c+r)`. Translation preserves Lebesgue measure, and G04 at `b,r/2` gives at least `(7/32)r`. |
| A10 | 461–467 | If `c>1-r/2`, then `B∩(1-r/2,1]⊆C∩(c-r,c+r)`. G04 at endpoint `1` and radius `r/2`, using `B⊆[0,1]`, again gives at least `(7/32)r`. The single endpoint has zero measure. |
| A11 | 466–469 | For **every** `c∈C`, `0<r≤1`, `Leb(C∩(c-r,c+r))≥(7/32)r`. Thus `C` is homogeneous (diameter one), has no isolated points, and is a Cantor set. This explicit universal constant is stronger than the existential homogeneity in M06 and is actually proved in the manuscript. |

## Context and provenance

These eight entries describe the paper’s motivation, sources and authorship. Their inclusion records what the manuscript says. Lean checks the mathematical results identified in the coverage table.

| Source lines | Role in the paper |
|---|---|
| 44–52 | DFG21 Theorem 1.2, Remark 1.3(d), and Section 6 Question 4 provide the motivating Fibonacci examples/question. Those potentials are described as uniformly recurrent and outside the Bohr AP class. The present examples are claimed to answer that question. |
| 100–102 | DFG19 Theorem 1.1 gives multidimensional LP spectra of zero lower box dimension on bounded energy intervals. |
| 102–105 | KPS26 gives a half-line in the AC spectrum for a class of multidimensional quasiperiodic trigonometric-polynomial potentials. |
| 106–108 | FL17 Corollary 1.2 gives 1D LP examples with purely AC spectrum on a nowhere dense set homogeneous at small scales. |
| 112–114 | GLW26 Theorem 4: two Cantor sets of zero lower box dimension can have a sum containing an interval. This explains why a single dimension bound is insufficient for G01. |
| 136–141 | Proposition 2.1's cover estimate is attributed as implicit in DFG19 Theorem 1.2 proof, equations (3.2)–(3.4). The provided argument specializes to a fixed energy window and normalizes the bottom to zero. |
| 208–210 | MS09 Example 5.3: a positive-measure compact subset of the real line can have no homogeneous subset of positive diameter. |
| 472–475 | Source construction arose in the author's interaction with ChatGPT 6; the author declares responsibility for the paper. |
