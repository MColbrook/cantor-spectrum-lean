module

public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasurePoissonLower

/-! # The Poisson lower comparison on every measurable real set

The genuine weighted measure is evaluated as the literal carrier
Poisson integral. Actual measure order gives the lower bound on every
measurable set, retaining all zero-mass cases.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem carrierPoissonMeasure_real_apply (K : Set ℝ) {p : ℂ} (hp : 0 < p.im)
    {F : Set ℝ} (hF : MeasurableSet F) :
    (carrierPoissonMeasure K p).real F=∫t in K∩F,upperHalfPlanePoissonKernel p t := by
  rw [carrierPoissonMeasure,withDensity_real_apply_eq_integral
    (measurable_upperHalfPlanePoissonKernel p).ennreal_ofReal.aemeasurable
    (Eventually.of_forall (fun t _ => ENNReal.ofReal_lt_top)) hF.nullMeasurableSet]
  simp_rw [ENNReal.toReal_ofReal (upperHalfPlanePoissonKernel_nonneg hp.le _)]
  rw [Measure.restrict_restrict hF,inter_comm]

theorem actual_point_harmonic_measure_poisson_lower {K : Set ℝ} (hK : MeasurableSet K)
    (hpositive : ∀f : C(K,ℝ), (∀x,0 ≤ f x) →
      ∃W : BoundedDirichletInfinityWitness K f, ∀z,0 ≤ W.extension z)
    {p : ℂ} (hp : 0 < p.im) (mu : Measure K) (hmu : IsHarmonicMeasureAtPoint K p mu)
    {F : Set ℝ} (hF : MeasurableSet F) :
    (∫t in K∩F,upperHalfPlanePoissonKernel p t) ≤ (mu.map Subtype.val).real F := by
  letI : IsProbabilityMeasure mu := hmu.1
  have ho := carrierPoissonMeasure_le_actual_point hK hpositive hp mu hmu
  have ht := ENNReal.toReal_mono (measure_ne_top (mu.map Subtype.val) F) (Measure.le_iff'.mp ho F)
  change (carrierPoissonMeasure K p).real F ≤ (mu.map Subtype.val).real F at ht
  rw [carrierPoissonMeasure_real_apply K hp hF] at ht
  exact ht

#print axioms carrierPoissonMeasure_real_apply
#print axioms actual_point_harmonic_measure_poisson_lower

end Cantor.InverseSpectral.DirectCauchy
