module

public import Cantor.InverseSpectral.DirectCauchy.RelativeA1MassComparison

/-! # Literal weighted carrier masses and their proved local comparison

The actual density measure is evaluated as the actual Bochner integral.
Its zero extension off the carrier makes the carrier intersection
literal. The preceding integrated relative A1 inequality therefore
applies directly to the real masses of the actual weighted measure.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set

theorem supported_density_real_apply {K : Set ℝ} (hK : MeasurableSet K)
    {w : ℝ→ℝ} (hwm : Measurable w) (hw0 : ∀t,0≤w t) (hzero : ∀t∉K,w t=0)
    {F : Set ℝ} (hF : MeasurableSet F) :
    (volume.withDensity (fun t => ENNReal.ofReal (w t))).real F=∫t in K∩F,w t := by
  rw [withDensity_real_apply_eq_integral hwm.ennreal_ofReal.aemeasurable
    (Eventually.of_forall (fun t _ => ENNReal.ofReal_lt_top)) hF.nullMeasurableSet]
  simp_rw [ENNReal.toReal_ofReal (hw0 _)]
  have hindicator : K.indicator w=w := by
    funext t
    by_cases ht : t∈K
    · exact indicator_of_mem ht w
    · simp only [indicator_of_notMem ht,hzero t ht]
  calc
    (∫t in F,w t)=(∫t in F,K.indicator w t) := by rw [hindicator]
    _=∫t in F∩K,w t := setIntegral_indicator hK
    _=∫t in K∩F,w t := by rw [inter_comm]

theorem relativeA1_weighted_carrier_mass_comparison {K : Set ℝ} {w : ℝ→ℝ}
    {A kappa x a R r : ℝ} (hK : IsClosed K) (hwm : Measurable w) (hw : LocallyIntegrable w)
    (hw0 : ∀t,0≤w t) (hzero : ∀t∉K,w t=0) (hA : 0≤A) (hA1 : HasRelativeA1Bound K w A)
    (hx : x∈K) (hR : 0<R) (hR1 : R≤1)
    (hsub : ball a r⊆ball x R) (hmass : kappa*r≤volume.real (K∩ball a r)) :
    kappa*r*(volume.withDensity (fun t => ENNReal.ofReal (w t))).real (ball x R)≤
      (2*A*R)*(volume.withDensity (fun t => ENNReal.ofReal (w t))).real (ball a r) := by
  rw [supported_density_real_apply hK.measurableSet hwm hw0 hzero measurableSet_ball,
    supported_density_real_apply hK.measurableSet hwm hw0 hzero measurableSet_ball]
  exact relativeA1_nested_ball_mass_comparison hK hw hw0 hA hA1 hx hR hR1 hsub hmass

#print axioms supported_density_real_apply
#print axioms relativeA1_weighted_carrier_mass_comparison

end Cantor.InverseSpectral.DirectCauchy
