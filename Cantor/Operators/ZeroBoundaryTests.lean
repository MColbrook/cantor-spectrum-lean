module

public import Cantor.Operators.SmoothZeroTruncationBounds
public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Topology.MetricSpace.Bounded

/-! # Actual smooth compact tests from classical zero boundary values

The zero-neighborhood truncations of an actual smooth function, continuous
and zero on the boundary of a bounded open set, extend by zero to genuine
compactly supported smooth test functions. No Sobolev trace premise is
assumed. This is the geometric input to the strong H¹ approximation.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open Bornology Filter InnerProductSpace Metric Set TopologicalSpace
open scoped Topology ContDiff Gradient Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def zeroBoundaryTruncation (Ω : Opens E) (u : E→ℝ) (epsilon : ℝ) (x : E) : ℝ :=
  by classical exact if x∈Ω then zeroTruncation epsilon (u x) else 0

@[simp] theorem zeroBoundaryTruncation_eq {Ω : Opens E} {u : E→ℝ} {epsilon : ℝ} {x : E}
    (hx : x∈Ω) : zeroBoundaryTruncation Ω u epsilon x=zeroTruncation epsilon (u x) := by
  simp only [zeroBoundaryTruncation,if_pos hx]

def zeroBoundaryLevelSet (Ω : Opens E) (u : E→ℝ) (epsilon : ℝ) : Set E :=
  closure (Ω : Set E)∩{x | epsilon≤|u x|}

theorem isCompact_zeroBoundaryLevelSet {Ω : Opens E} (hb : IsBounded (Ω : Set E))
    {u : E→ℝ} (hc : ContinuousOn u (closure (Ω : Set E))) (epsilon : ℝ) :
    IsCompact (zeroBoundaryLevelSet Ω u epsilon) := by
  apply hb.isCompact_closure.of_isClosed_subset
    (hc.abs.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici) inter_subset_left

theorem zeroBoundaryLevelSet_subset {Ω : Opens E} {u : E→ℝ}
    (hzero : ∀x∈frontier (Ω : Set E),u x=0) {epsilon : ℝ} (hepsilon : 0<epsilon) :
    zeroBoundaryLevelSet Ω u epsilon⊆Ω := by
  intro x hx
  by_contra hxΩ
  have hz := hzero x (Ω.isOpen.frontier_eq ▸ ⟨hx.1,hxΩ⟩)
  have hle : epsilon≤0 := by
    have ht : epsilon≤|u x| := hx.2
    rwa [hz,abs_zero] at ht
  exact (not_le_of_gt hepsilon) hle

theorem support_zeroBoundaryTruncation_subset {Ω : Opens E} {u : E→ℝ}
    {epsilon : ℝ} (hepsilon : 0<epsilon) :
    Function.support (zeroBoundaryTruncation Ω u epsilon)⊆zeroBoundaryLevelSet Ω u epsilon := by
  intro x hx
  by_cases hxΩ : x∈Ω
  · refine ⟨subset_closure hxΩ,?_⟩
    by_contra hnot
    have hz := zeroTruncation_eq_zero hepsilon (le_of_not_ge hnot)
    exact hx (by rwa [zeroBoundaryTruncation_eq hxΩ])
  · exact (hx (by simp only [zeroBoundaryTruncation,if_neg hxΩ])).elim

theorem tsupport_zeroBoundaryTruncation_subset_level {Ω : Opens E}
    {u : E→ℝ} (hc : ContinuousOn u (closure (Ω : Set E)))
    {epsilon : ℝ} (hepsilon : 0<epsilon) :
    tsupport (zeroBoundaryTruncation Ω u epsilon)⊆zeroBoundaryLevelSet Ω u epsilon :=
  closure_minimal (support_zeroBoundaryTruncation_subset hepsilon)
    (hc.abs.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici)

theorem zeroBoundaryTruncation_spec {Ω : Opens E} (hb : IsBounded (Ω : Set E))
    {u : E→ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (hc : ContinuousOn u (closure (Ω : Set E)))
    (hzero : ∀x∈frontier (Ω : Set E),u x=0) {epsilon : ℝ} (hepsilon : 0<epsilon) :
    ContDiff ℝ ∞ (zeroBoundaryTruncation Ω u epsilon) ∧
      HasCompactSupport (zeroBoundaryTruncation Ω u epsilon) ∧
      tsupport (zeroBoundaryTruncation Ω u epsilon)⊆Ω := by
  have hK := isCompact_zeroBoundaryLevelSet hb hc epsilon
  have hsupport := tsupport_zeroBoundaryTruncation_subset_level hc hepsilon
  have hKsub := zeroBoundaryLevelSet_subset hzero hepsilon
  refine ⟨?_,hK.of_isClosed_subset (isClosed_tsupport _) hsupport,hsupport.trans hKsub⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x∈Ω
  · apply ((contDiff_zeroTruncation epsilon).contDiffAt.comp x
      (hu.contDiffAt (Ω.isOpen.mem_nhds hx))).congr_of_eventuallyEq
    filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
    exact zeroBoundaryTruncation_eq hy
  · apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (fun hxK=>hx (hKsub hxK))] with y hy
    exact image_eq_zero_of_notMem_tsupport (fun hyS=>hy (hsupport hyS))

noncomputable def zeroBoundaryTest (Ω : Opens E) (hb : IsBounded (Ω : Set E))
    (u : E→ℝ) (hu : ContDiffOn ℝ ∞ u Ω) (hc : ContinuousOn u (closure (Ω : Set E)))
    (hzero : ∀x∈frontier (Ω : Set E),u x=0) (epsilon : ℝ) (hepsilon : 0<epsilon) : 𝓓(Ω,ℝ) :=
  ⟨zeroBoundaryTruncation Ω u epsilon,(zeroBoundaryTruncation_spec hb hu hc hzero hepsilon).1,
    (zeroBoundaryTruncation_spec hb hu hc hzero hepsilon).2.1,
    (zeroBoundaryTruncation_spec hb hu hc hzero hepsilon).2.2⟩

theorem gradient_zeroBoundaryTruncation {Ω : Opens E} {u : E→ℝ}
    (hu : ContDiffOn ℝ ∞ u Ω) (epsilon : ℝ) {x : E} (hx : x∈Ω) :
    ∇ (zeroBoundaryTruncation Ω u epsilon) x=
      zeroTruncationSlope epsilon (u x) • ∇ u x := by
  have hD : DifferentiableAt ℝ u x :=
    (hu.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hgrad := (hasDerivAt_zeroTruncation epsilon (u x)).comp_hasGradientAt hD.hasGradientAt
  apply HasGradientAt.gradient
  apply hgrad.congr_of_eventuallyEq
  filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
  exact zeroBoundaryTruncation_eq hy

#print axioms isCompact_zeroBoundaryLevelSet
#print axioms zeroBoundaryLevelSet_subset
#print axioms support_zeroBoundaryTruncation_subset
#print axioms tsupport_zeroBoundaryTruncation_subset_level
#print axioms zeroBoundaryTruncation_spec
#print axioms gradient_zeroBoundaryTruncation

end Cantor.Operators


