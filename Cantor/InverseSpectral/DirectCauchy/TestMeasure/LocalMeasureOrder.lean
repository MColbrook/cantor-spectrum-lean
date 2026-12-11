module

public import Cantor.InverseSpectral.DirectCauchy.TestMeasure.SetDomination

/-! # Local measure order from actual nonnegative compact tests

Pass to the open subtype and extend genuine compact tests by zero.
The attributed TauCeti nonnegative compact-test measure-order theorem
then gives actual restricted-measure domination, without a boundary
regularity or absolute-continuity premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set TopologicalSpace
open Topology
open scoped Topology ENNReal NNReal CompactlySupported

theorem restrict_le_of_nonneg_integral_compact_tests {nu eta : Measure ℝ}
    [IsFiniteMeasure nu] [IsFiniteMeasure eta] {U : Set ℝ} (hU : IsOpen U)
    (h : ∀ f : C_c(ℝ, ℝ), (∀ x, 0 ≤ f x) → tsupport f ⊆ U →
      (∫ x, f x ∂nu) ≤ ∫ x, f x ∂eta) :
    nu.restrict U ≤ eta.restrict U := by
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  have he : IsOpenEmbedding ((↑) : U → ℝ) := hU.isOpenEmbedding_subtypeVal
  have hcomp : nu.comap ((↑) : U → ℝ) ≤ eta.comap ((↑) : U → ℝ) := by
    apply TauCeti.measure_le_of_lintegral_le_on_compactlySupported
    intro f
    let g : C_c(U, ℝ) := f.compLeft ⟨fun t : ℝ≥0 => (t : ℝ), continuous_subtypeVal⟩
    have hgeq (x : U) : g x = (f x : ℝ) :=
      CompactlySupportedContinuousMap.compLeft_apply rfl f x
    have hg : ∀ x : U, 0 ≤ g x := by intro x; rw [hgeq]; exact (f x).property
    have hge : ∀ x : ℝ, 0 ≤ g.extendZero he x := by
      intro x
      by_cases hx : x ∈ range ((↑) : U → ℝ)
      · obtain ⟨y, rfl⟩ := hx
        simpa using hg y
      · rw [g.extendZero_apply_of_notMem_range he hx]
    have ht := h (g.extendZero he) hge
      ((CompactlySupportedContinuousMap.tsupport_extendZero he g).trans_subset
        (Subtype.coe_image_subset _ _))
    rw [CompactlySupportedContinuousMap.integral_extendZero he,
      CompactlySupportedContinuousMap.integral_extendZero he] at ht
    have hl := ENNReal.ofReal_le_ofReal ht
    rw [ofReal_integral_eq_lintegral_ofReal g.integrable (ae_of_all _ hg),
      ofReal_integral_eq_lintegral_ofReal g.integrable (ae_of_all _ hg)] at hl
    simpa only [hgeq, ENNReal.ofReal_coe_nnreal] using hl
  have hm := Measure.map_mono hcomp measurable_subtypeVal
  simpa only [map_comap_subtypeVal hU.measurableSet] using hm

#print axioms restrict_le_of_nonneg_integral_compact_tests

end Cantor.InverseSpectral.DirectCauchy
