module

public import Cantor.InverseSpectral.DirectCauchy.RelativeA1Ball

/-! # Actual relative A1 mass comparison for nested carrier balls

The almost-everywhere A1 inequality is genuinely integrated on the
smaller carrier ball. Its actual homogeneous Lebesgue mass then compares
the two weighted masses. The cross-multiplied statement needs no
positive weighted-mass premise and does not divide by an unknown mass.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set

theorem relativeA1_nested_ball_mass_comparison {K : Set ℝ} {w : ℝ→ℝ}
    {A kappa x a R r : ℝ} (hK : IsClosed K) (hw : LocallyIntegrable w)
    (hw0 : ∀t,0≤w t) (hA : 0≤A) (hA1 : HasRelativeA1Bound K w A)
    (hx : x∈K) (hR : 0<R) (hR1 : R≤1)
    (hsub : ball a r⊆ball x R) (hmass : kappa*r≤volume.real (K∩ball a r)) :
    kappa*r*(∫t in K∩ball x R,w t)≤(2*A*R)*(∫t in K∩ball a r,w t) := by
  letI : IsFiniteMeasure (volume.restrict (K∩ball a r)) := isFiniteMeasure_restrict.mpr
    (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)
  have hsmall : IntegrableOn w (K∩ball a r) :=
    (hw.integrableOn_isCompact (isCompact_closedBall a r)).mono_set
      (fun t ht => ball_subset_closedBall ht.2)
  have hpoint := ae_restrict_of_ae_restrict_of_subset
    (show K∩ball a r⊆K∩ball x R from fun t ht => ⟨ht.1,hsub ht.2⟩)
    (hA1 x hx R hR hR1)
  have hint := integral_mono_ae (integrable_const (∫t in K∩ball x R,w t))
    (hsmall.const_mul (A*volume.real (K∩ball x R))) hpoint
  simp only [integral_const,smul_eq_mul,integral_const_mul,
    measureReal_restrict_apply MeasurableSet.univ,univ_inter] at hint
  have hlarge0 : 0≤∫t in K∩ball x R,w t := integral_nonneg hw0
  have hsmall0 : 0≤∫t in K∩ball a r,w t := integral_nonneg hw0
  have hvolume : volume.real (K∩ball x R)≤2*R := by
    have h := measureReal_mono (μ:=volume) (s₁:=K∩ball x R) (s₂:=ball x R) inter_subset_right
    simpa only [Real.volume_real_ball hR.le] using! h
  calc
    kappa*r*(∫t in K∩ball x R,w t)≤volume.real (K∩ball a r)*(∫t in K∩ball x R,w t) :=
      mul_le_mul_of_nonneg_right hmass hlarge0
    _≤(A*volume.real (K∩ball x R))*(∫t in K∩ball a r,w t) := hint
    _≤(A*(2*R))*(∫t in K∩ball a r,w t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvolume hA) hsmall0
    _=(2*A*R)*(∫t in K∩ball a r,w t) := by ring

#print axioms relativeA1_nested_ball_mass_comparison

end Cantor.InverseSpectral.DirectCauchy
