# Manuscript claims and their Lean proofs

Each row identifies the formal definitions or results corresponding to the same entry in the [manuscript claim inventory](statement_inventory.md). The six numbered paper results have proofs. The other rows describe supporting arguments, mathematical conventions and the particular forms of cited results needed in this construction. In particular, row I02 records how the inverse-existence conclusion used here is obtained.

The original mapping was reviewed by the Codex AI agent `cover_asymptotics`, which also contributed some covering and analytic proofs. The [release statement comparison](statement-comparison.md) rechecked the source correspondence and the descriptions of the proof arguments. File stems below refer to modules under [Cantor](../Cantor). The [public solution](../Solution.lean) exposes the selected results under the namespace `CantorPaper`. [Review declarations and checking evidence](REVIEW.md).

## Definitions and conventions

| ID | Lean coverage |
|---|---|
| D01 | `Operators/{Domain,Potential,FreeSelfAdjoint,CanonicalSpectrumBridge}`: genuine complex L2, exact distributional H2 domain and full weak graph of `-Delta+V`; self-adjointness proved. The Challenge constrains the actual operator definitions by these properties. |
| D02 | Bounded continuous real functions use their actual supremum norm throughout; no integral-norm surrogate. |
| D03 | `AlmostPeriodic`: every positive tolerance, strict supremum translation error, one uniform finite radius at every centre. Closed-ball radius convention is equivalent by increasing the radius. |
| D04 | `AlmostPeriodic` and `ThinSpectrum/LPCompletion`: actual norm limits of continuous functions with a positive period, and LP implies Bohr AP. |
| D05 | `Geometry` and `CantorConstruction`: nonempty, compact, perfect and nowhere dense are separate conclusions. Positive measure is compatible with this definition. |
| D06 | `Geometry`, `MainAssembly/HalfLineData`: closedness, positive diameter and all stated radii retained. Unbounded spectra use every finite positive real radius. |
| D07 | `CoverAsymptotics/FiniteSumCovers` and `MainAssembly/CoordinateAssembly`: finite repeated Minkowski sums; natural multiplicities are positive where the paper uses positive integers. Scalar dilation is separately named. |
| D08 | Actual one-dimensional H2 Schrödinger graph and canonical real spectrum, not a freely assigned set-valued model. |
| D09 | Actual Lebesgue measure; `Merging/Interval.gap_eq_sInf` proves the interval separation is the infimum of pairwise distances, including zero for touching intervals. |
| D10 | `CoverAsymptotics` and `Merging/Power`: natural log, exact log-base-two quotient, positive integer bases and genuine real powers. Limits are along natural indices at infinity. |

## The main theorem and changes of energy

| ID | Lean coverage |
|---|---|
| M01 | In [Solution.lean](../Solution.lean), `CantorPaper.cantor_spectrum_and_half_line` covers every integer $d=k+1$ with $k≥1$, every $η>0$ and every $0<ε<1$. The inverse theorem supplies the one-dimensional potential used in the assembly. |
| M02 | Checked actual AP and strict uniform norm for the same unconditional main witness in `AlmostPeriodic`, `FinalAssembly` and the Solution wrapper. |
| M03 | Checked entire exact spectrum `C union [1,infinity)` of that actual continuum operator in `CoordinateAssembly`, `SpectralSets` and final Solution. No closure or extra low-energy points are allowed. |
| M04 | Both endpoints and inclusion in `[0,1]` are retained in `Geometry.geometric_assembly`, `FinalAssembly` and the full proved main statement. |
| M05 | Strict measure inequality, simultaneous with strict small norm, is retained by the common choice `gamma < min(epsilon,eta/2)`. |
| M06 | Checked all-vector actual canonical PVM pure AC, all Cantor clauses and explicit homogeneity for the same unconditional main witness. Pure AC includes the whole low-energy Cantor part. |
| M07 | `repeatedSeparatedPotential` is an actual equality of functions with the same `u` in the first `k=d-1` coordinates; LP and AP are not replaced by arbitrary predicates. |
| M08 | Checked genuine L2 unitary, exact graph, the scalar image of the spectrum under multiplication by $L$, exact norm `L*norm`, AP and pure AC for every `L>0` in the dilation modules; `MainAssembly/TransitionCorollary` applies these to actual main witnesses and proves the precise scaled Cantor/half-line image. |
| M09 | Checked `TransitionCorollary.exists_actual_prescribed_transition`: apply the unconditional main construction with eta/L, obtain strict norm<eta and transition L; arbitrary shift a gives minimum a, transition L+a, actual AP/pure AC and strict norm<eta+abs(a). |

## Thin limit-periodic spectra

| ID | Lean coverage |
|---|---|
| T01 | The compared result `CantorPaper.thin_limit_periodic_spectrum` uses the [literal iteration](../Cantor/ThinSpectrum/ManuscriptIteration/Proposition.lean). It gives one $c>0$ and positive scales $T_n$ tending to infinity, taken from the periodic approximants. Each cover uses at most $cT_n$ intervals of length $2\exp(-\sqrt{T_n})$. The same potential has the strict norm bound and spectral minimum zero. |
| T02 | Checked `ThinSpectrum/SharpBandCount` and the sharp band-count declaration in the Challenge: exact `1+(T/pi)*sqrt(R+norm q)`, including closed-gap/edge multiplicity. |
| T03 | For every fixed perturbation tolerance and $R>1$, every sufficiently large integer multiple of the original period has an approximant within that tolerance. The bound is on the Lebesgue measure of the perturbed spectral set in $[-R,R]$. This is the manuscript’s coupling-one specialization of DFL17. [Lean statement](../Challenge.lean#L352) |
| T04 | Checked `ThinSpectrum/ManuscriptIteration/Selection`: exact `a=min(alpha/3,1/4)`, `q0=0`, `T0=1`, `e1=a/2`. This is a separate literal construction, not inferred from the Baire proof. |
| T05 | Checked actual stage witness with integer-multiple periods, doubling, strict increment and window `[-3,3]` measure budget, using the checked every-large-period theorem. |
| T06 | Checked `ManuscriptIteration/{Estimates,Limit}`: exact error minimum, positivity, geometric bound and strict limit norm. The first strict increment is retained separately. |
| T07 | Checked literal telescoping tail `norm(q-qn)<=2e(n+1)<=delta_n/2`, with stage n storing e_(n+1). |
| T08 | Checked `ThinSpectrum/{Minimum,Normalization}`: attained spectral minimum, absolute bound by the true uniform norm, exact spectral shift and preserved LP. |
| T09 | Checked actual spectral stability, minimum normalization and `ManuscriptIteration/SpectralCover.normalized_cover_inflation_half`, applied to the literal qn witness in `ManuscriptIteration/Proposition`. |
| T10 | The literal recursion uses a finite band-edge cover and the constant $c=3+(2/\pi)\sqrt{5}$. Enlarging by half the stage scale at each end gives exactly $2\exp(-\sqrt{T_n})$. The paper uses the sharp band count for the linear growth estimate. Lean proves that sharper count separately in T02. [Cover proof](../Cantor/ThinSpectrum/ManuscriptIteration/Proposition.lean#L60) |
| T11 | Checked `CoverAsymptotics/FiniteSumCovers`: enumerate all fixed positive-k tuples; count bounded by the kth power and interval length by k times the original length. Coincident tuples cause no cardinality assumption. |
| T12 | Checked `CoverAsymptotics` thin-cover module: discard a finite prefix, actual positive rho below one, exact logarithmic ratio tending to infinity; no dimension-only weakening. |

## Construction of the homogeneous Cantor set

| ID | Lean coverage |
|---|---|
| G01 | Checked `CoversFromSets`, `Covers`, `CoverAsymptotics`: arbitrary nonempty compact D, no location assumption, full quantified covering hypothesis. General bounded-set diameter covers include the source interval conventions. |
| G02 | [CantorConstruction.lean](../Cantor/CantorConstruction.lean), `Cantor.homogeneous_cantor_nowhere_dense_sum`, gives a compact subset of $[0,1]$ with both endpoints and the strict measure bound. |
| G03 | Same complete theorem: the entire Minkowski sum D+B is nowhere dense. |
| G04 | Same theorem: every point, every `0<r<=1`, exact universal `7/16`. |
| G05 | Same theorem: nonempty compact perfect nowhere dense B; endpoint diameter one and density exclude isolated points. |
| G06 | The [compact-null-set construction](../Cantor/NullSumConstruction.lean), `Cantor.exists_large_compact_nowhereDense_sum_of_null`, applies to any compact null $D$ and $0<γ<1$, including empty $D$. This result is also a Comparator target. |
| G07 | Checked `CoverAsymptotics/RationalTargets`, `GapConstruction`: surjective enumeration of all nonempty rational intervals and arbitrary forbidden-set-avoiding target choices. |
| G08 | The cover estimate gives nullity. The chosen target avoids all endpoint translates. Compactness gives a positive common lower bound for all distances between the reflected target and the finite endpoint set. The paper takes the infimum distance itself. [Stage construction](../Cantor/GapStage.lean#L148) |
| G09 | Checked `CoverAsymptotics.exists_stage_smallness`: exact real exponent, fixed-stage multiplier, both strict smallness bounds, no boundedness of M assumption. |
| G10 | Reflect, enlarge and filter the cover, then merge it. The resulting family has at most $M_j$ members and total length **at most** $L$, strictly below the stage allowance. Every output interval meets the retained target. The family is empty when there is nothing to cover. [Stage construction](../Cantor/GapStage.lean#L172) |
| G11 | Each new interval stays strictly beyond the required endpoint buffer. Lean proves a pointwise lower bound for its distance from every old endpoint using the positive separation chosen in G08. [Endpoint protection](../Cantor/GapStage.lean#L78) |
| G12 | Checked old-gap and exterior-buffer separation in `GapStage` and the staged invariant, with the new gap length on the right. |
| G13 | The proved stage data give a finite family of buffered, separated open gaps, protection of old endpoints, and omission of the chosen target. Sorting the endpoints gives the paper’s decomposition of the remainder into nondegenerate closed intervals. The released stage statement expresses the finite gap data. [Stage statement](../Cantor/GapStage.lean#L127) · [Recursion](../Cantor/GapConstruction.lean) |
| G14 | Lean represents the limit as $[0,1]$ minus the union of all open gaps, equivalently the intersection of the successive remainders. The separated gaps, strict measure budget and dense omitted targets are proved. [Recursion](../Cantor/GapConstruction.lean) · [Budget](../Cantor/GapMeasureBudget.lean#L53) · [Limit construction](../Cantor/CantorConstruction.lean) |
| G15 | Checked `GapDensity`: first meeting generation and a longest meeting gap; actual finite nonempty maximum. |
| G16 | Checked `GapDensity` with the stage separation: every other meeting gap has length at most `2r/tau_n`. |
| G17 | Paper stage $n=1$ is Lean index zero. The series sums to $1/16$, and the small-radius estimate gives $7r/8$ for $0<r\le 1/2$. [Exact constants](../Cantor/Constants.lean) · [Small-radius estimate](../Cantor/GapHomogeneity.lean#L22) |
| G18 | Checked exterior interval case in `GapStage`/`GapDensity`; no unproved assumption that the query interval stays in `[0,1]`. |
| G19 | Checked radius monotonicity and `Geometry.perfect_of_local_density`, plus translation/subset nowhere-density argument in `CantorConstruction`. |

## Interval merging

| ID | Lean coverage |
|---|---|
| L01 | Checked `Merging`, `IntervalMergingStatement`: empty input permitted, genuine bounded nonempty open intervals, at most M pairwise disjoint output intervals, both covering directions. |
| L02 | Checked actual infimum-distance separation, exact multiplier tau and minimum of the two lengths. |
| L03 | Checked exact real `log(tau+2)/log 2` exponent and total length cost `delta*M^p`; not replaced by an integer exponent. |
| L04 | Lean gives each input interval weight one. Its length is at most $\delta$, so the weighted length invariant holds initially. The paper instead starts with components of the union weighted by the number of input intervals they contain. [Initialization](../Cantor/Merging.lean#L46) |
| L05 | Lean removes an offending pair and inserts its open convex hull with the sum of those two weights. Other members may overlap the hull and be merged later. The same real-power inequality controls its length. The manuscript also absorbs every intervening interval in that step. [Binary merge](../Cantor/Merging/Weighted.lean#L32) · [Recursive update](../Cantor/Merging/Weighted.lean#L108) |
| L06 | Checked `Merging/Power`: real-power convexity/monotonicity and exact `2^p=tau+2`. |
| L07 | Each merge strictly decreases the number of members, preserves both covering properties and does not increase total weight. Final separation gives disjointness and the real-power estimate gives the stated total-length bound. [Weighted recursion](../Cantor/Merging/Weighted.lean) · [Final bound](../Cantor/Merging.lean) |

## Inverse spectral realization

| ID | Lean coverage |
|---|---|
| I01 | The [inverse construction](../Cantor/MainAssembly/OriginalInverse.lean) supplies `CantorPaper.inverse_spectral_realization` in [Solution.lean](../Solution.lean). Empty, finite and infinite gap families are all covered. The original closedness, minimum, unboundedness, all-finite-radius homogeneity and gap-summability hypotheses suffice for the non-strict total-gap norm bound. |
| I02 | The paper invokes the parametrization of reflectionless operators by Dirichlet divisors. Lean directly constructs a witness for the required existence theorem. Its infinite-gap argument proves a homeomorphism between divisor and character tori and uses the lower-endpoint initial data. This establishes the realization used in Proposition 4.1. The public result does not assert an operator-level reflectionlessness predicate or the general classification invoked in the paper. [Abel map](../Cantor/InverseSpectral/InfiniteAbel/ActualAbelInjectivity.lean) · [Realization](../Cantor/MainAssembly/OriginalInverse.lean#L26) |
| I03 | Checked the actual continuous Bohr AP potential, exact operator spectrum and all-vector PVM pure AC in `CompactInverse/{ActualTraceLimit,ActualPotential,ActualSpectrum}` and `OriginalInverse`. Actual uniform inverse convergence on the whole compact character torus gives whole-real-line uniform potential convergence at fixed physical frequencies. The required GY06 conclusions are proved for this actual constructed potential, not supplied by an applicability axiom. |
| I04 | For the constructed infinite-gap witness the pointwise trace series has terms $(b-a)\cos\theta$. The angular divisor identity identifies each with $a+b-2\mu$, with $a\le\mu\le b$ and $\mu=a$ at angle zero. Absolute domination by gap widths gives summability. The finite-gap trace and empty-gap case are handled in the realization. [Infinite-gap trace](../Cantor/InverseSpectral/InfiniteAbel/CompactInverse/ActualPotential.lean#L35) · [Angular divisor](../Cantor/InverseSpectral/InfiniteAbel/AngularDivisors.lean#L38) · [Finite-gap trace](../Cantor/InverseSpectral/Realization/GreenTrace.lean) |
| I05 | The bounded continuous trace-series potential has a direct every-point uniform norm bound by the full gap sum, stronger than merely retaining an almost-everywhere bound. |

## Finite tensor sums

| ID | Lean coverage |
|---|---|
| O01 | Checked full arbitrary nonempty finite tensor family, actual self-adjoint unbounded tensor sum/closed algebraic graph, exact Minkowski spectrum and pure AC from any one factor. |
| O02 | Checked lower-bound-based closedness of the finite spectral sum; no closure is appended to the paper's right-hand side. |
| O03 | The ordinary action on domain tensors and both spectral inclusions are proved. For the reverse inclusion Lean uses positive scalar spectral mass in intervals about the factor energies. Convolution gives positive mass near their sum. The paper uses approximate eigenvectors and a tensor residual bound for this step. That residual estimate is not separately asserted by the compared theorem. [Tensor graph action](../Cantor/TensorSpectrum/GraphAction.lean#L73) · [Reverse inclusion](../Cantor/TensorSpectrum/SumSpectrum.lean#L68) |
| O04 | Lean proves the binary scalar-measure convolution identity on pure tensors, extends null-set annihilation to the completed tensor product, and inducts on the finite family to obtain pure absolute continuity. [Convolution](../Cantor/TensorSpectrum/SpectralConvolution.lean#L49) · [Dense-span argument](../Cantor/TensorSpectrum/DenseAC.lean) · [Finite family](../Solution.lean#L267) |

## Assembly of the multidimensional potential

| ID | Lean coverage |
|---|---|
| A01 | The assembly applies Proposition 2.1’s conclusion with $\alpha=\eta/(2k)$. It uses the library’s Baire-category construction of this witness. The separately compared Proposition 2.1 uses the periodic recursion. In each proof the chosen potential has all the required properties. Its compact spectral slice contains zero, and its $k$-fold sum satisfies the cover hypothesis. [Assembly](../Cantor/MainAssembly/GeometricInputs.lean#L57) · [Alternative construction](../Cantor/ThinSpectrum/ThinLimit.lean#L26) |
| A02 | Checked common gamma choice with strict inequalities below both epsilon and eta/2. |
| A03 | Checked `MainAssembly/HalfLineData`: actual E closed, min zero, unbounded and all-finite-radius `7/16` density. |
| A04 | Checked actual complementary-gap enumeration/measure identity, strict gap sum below gamma, and the same actual inverse-produced w with norm no larger than that sum. |
| A05 | Checked strict uniform norm and Cartesian almost-period construction, using the same u in all first coordinates. |
| A06 | Checked `EuclideanTensor`: completed L2 tensor unitary, exact Schwartz graph/core identification on H2 and bounded coordinate potentials; actual pure AC transfers. |
| A07 | Checked `MainAssembly/SpectralSets`: exact low-energy clipping and whole half-line, using min zero and the endpoint 1 in B. |
| A08 | Checked compactness/nowhere density, endpoints, inclusion and strict measure by B subset C. |
| A09 | Checked first clipped-density case in `Geometry.clipped_sum_density`, using radius r/2 and translation invariance. |
| A10 | Checked second endpoint-density case with the correct set inclusion and harmless singleton endpoint measure. |
| A11 | Checked exact `7/32` density and all Cantor clauses, with diameter one, for the unconditional main witness. The inverse theorem supplies the required one-dimensional potential. |
