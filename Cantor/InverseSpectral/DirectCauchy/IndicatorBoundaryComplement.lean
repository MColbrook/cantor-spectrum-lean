module

public import Cantor.InverseSpectral.DirectCauchy.IndicatorBoundary
public import Cantor.InverseSpectral.DirectCauchy.MeasurableHarmonicExtension

/-! # Closed-set and indicator-integral boundary limits

The actual probability complement identity turns the proved open-set
limit into the closed-set zero limit. Monotonicity then gives zero
outside the closure of any measurable set. The literal indicator
integral is identified with the actual pushed harmonic-measure value.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

variable {K : Set ℝ}
  (hpositive : ∀f : C(K,ℝ), (∀x,0 ≤ f x) →
    ∃W : BoundedDirichletInfinityWitness K f, ∀z,0 ≤ W.extension z)
  (mu : ℂ → Measure K) (hmu : ∀p,IsHarmonicMeasureAtPoint K p (mu p))

include hpositive hmu

theorem actual_harmonic_measure_closed_boundary_zero {F : Set ℝ} (hF : IsClosed F)
    {c : ℝ} (hc : c∈K) (hcF : c∉F) :
    Tendsto (fun p : ℂ => ((mu p).map Subtype.val).real F) (𝓝 (c:ℂ)) (𝓝 0) := by
  have hlim := actual_harmonic_measure_open_boundary_one hpositive mu hmu hF.isOpen_compl hc hcF
  have ht : Tendsto (fun p : ℂ => (1:ℝ)-((mu p).map Subtype.val).real Fᶜ)
      (𝓝 (c:ℂ)) (𝓝 ((1:ℝ)-1)) := tendsto_const_nhds.sub hlim
  have heq (p : ℂ) : (1:ℝ)-((mu p).map Subtype.val).real Fᶜ=((mu p).map Subtype.val).real F := by
    letI : IsProbabilityMeasure (mu p) := (hmu p).1
    rw [probReal_compl_eq_one_sub hF.measurableSet]
    ring
  simpa only [heq,sub_self] using! ht

theorem actual_harmonic_measure_boundary_zero_off_closure {O : Set ℝ}
    {c : ℝ} (hc : c∈K) (hcO : c∉closure O) :
    Tendsto (fun p : ℂ => ((mu p).map Subtype.val).real O) (𝓝 (c:ℂ)) (𝓝 0) := by
  have ht := actual_harmonic_measure_closed_boundary_zero hpositive mu hmu isClosed_closure hc hcO
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun p => measureReal_nonneg) (fun p => ?_)
  letI : IsProbabilityMeasure (mu p) := (hmu p).1
  exact measureReal_mono subset_closure

omit hpositive in
theorem indicator_boundaryHarmonicIntegral_eq_measure {O : Set ℝ} (hO : MeasurableSet O) (p : ℂ) :
    boundaryHarmonicIntegral mu ((Subtype.val ⁻¹' O).indicator (fun _ : K => (1:ℝ))) p=
      ((mu p).map Subtype.val).real O := by
  letI : IsProbabilityMeasure (mu p) := (hmu p).1
  rw [boundaryHarmonicIntegral,integral_indicator (measurable_subtypeVal hO)]
  simp only [integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply_univ,
    Measure.map_apply measurable_subtypeVal hO]

#print axioms actual_harmonic_measure_closed_boundary_zero
#print axioms actual_harmonic_measure_boundary_zero_off_closure
#print axioms indicator_boundaryHarmonicIntegral_eq_measure

end Cantor.InverseSpectral.DirectCauchy
