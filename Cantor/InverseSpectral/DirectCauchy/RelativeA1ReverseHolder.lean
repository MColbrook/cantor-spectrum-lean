module

public import Cantor.InverseSpectral.DirectCauchy.RelativeA1Ball

/-! # Actual weak reverse Holder bound from relative A1 and homogeneity

The weight is extended by zero off the carrier. Its relative A1 bound
and actual carrier density imply the real-line weak reverse square-root
inequality with constant `48*A/kappa^2`, for arbitrary ball centres.
This derives the Gehring hypothesis; it does not assume zero-extension A1.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set
open scoped Topology

theorem relativeA1_weak_reverse_holder_real {K : Set ℝ} {w : ℝ→ℝ} {A kappa y r : ℝ}
    (hK : IsClosed K) (hw : LocallyIntegrable w) (hw0 : ∀t,0≤w t)
    (hzero : ∀t∉K,w t=0) (hA : 0≤A) (hA1 : HasRelativeA1Bound K w A)
    (hk : 0<kappa)
    (hden : ∀a∈K,∀rho : ℝ,0<rho → rho≤1 →
      kappa*rho≤volume.real (K∩ball a rho)) (hr : 0<r) (hr1 : r≤1/3) :
    (∫x in ball y r,w x)/(2*r)≤
      (48*A/kappa^2)*((∫x in ball y (2*r),Real.sqrt (w x))/(4*r))^2 := by
  have hI0 : 0≤∫x in ball y r,w x := integral_nonneg (fun x => hw0 x)
  by_cases hmeet : (K∩ball y r).Nonempty
  · let S : Set ℝ := K∩ball y (2*r)
    have hSfinite : volume S≠⊤ :=
      measure_ne_top_of_subset inter_subset_right (by rw [Real.volume_ball];exact ENNReal.ofReal_ne_top)
    letI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hSfinite
    have hSwi : IntegrableOn w S :=
      (hw.integrableOn_isCompact (isCompact_closedBall y (2*r))).mono_set
        (fun x hx => ball_subset_closedBall hx.2)
    have hpoint := relativeA1_ball_point_bound hK hw hw0 hzero hA hA1 hr hr1 hmeet
    have hraw := measure_sq_mul_le_mul_integral_sqrt_sq hSwi (Eventually.of_forall hw0)
      hI0 (by positivity : 0≤6*A*r) hpoint
    rw [measureReal_restrict_apply_univ] at hraw
    obtain ⟨a,haK,hay⟩ := hmeet
    have hasub : ball a r⊆ball y (2*r) := by
      intro x hx
      apply mem_ball.mpr
      have htri := dist_triangle x a y
      have hxa := mem_ball.mp hx
      have hay' := mem_ball.mp hay
      linarith
    have hmass : kappa*r≤volume.real S := (hden a haK r hr (by linarith)).trans
      (measureReal_mono (fun x hx => ⟨hx.1,hasub hx.2⟩) hSfinite)
    have hindicator : K.indicator (fun x => Real.sqrt (w x))=(fun x => Real.sqrt (w x)) := by
      funext x
      by_cases hx : x∈K
      · simp only [indicator_of_mem hx]
      · simp only [indicator_of_notMem hx,hzero x hx,Real.sqrt_zero]
    have hsqrtEq : (∫x in S,Real.sqrt (w x))=
        (∫x in ball y (2*r),Real.sqrt (w x)) := by
      symm
      calc
        _ = ∫x in ball y (2*r),K.indicator (fun x => Real.sqrt (w x)) x := by rw [hindicator]
        _ = ∫x in ball y (2*r)∩K,Real.sqrt (w x) := setIntegral_indicator hK.measurableSet
        _ = _ := by rw [inter_comm]
    rw [hsqrtEq] at hraw
    have hmass0 : 0≤kappa*r := mul_nonneg hk.le hr.le
    have hraw' : (kappa*r)^2*(∫x in ball y r,w x)≤
        (6*A*r)*(∫x in ball y (2*r),Real.sqrt (w x))^2 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmass0 hmass 2) hI0).trans hraw
    have hdiv : (∫x in ball y r,w x)/(2*r)≤
        (3*A*(∫x in ball y (2*r),Real.sqrt (w x))^2)/(kappa^2*r^2) := by
      apply (div_le_div_iff₀ (by positivity : 0<2*r) (by positivity : 0<kappa^2*r^2)).mpr
      nlinarith [hraw']
    calc
      _≤(3*A*(∫x in ball y (2*r),Real.sqrt (w x))^2)/(kappa^2*r^2) := hdiv
      _ = _ := by field_simp;ring
  · have hzeroB : ∀x∈ball y r,w x=0 := by
      intro x hx
      exact hzero x (fun hxK => hmeet ⟨x,hxK,hx⟩)
    have hIB : (∫x in ball y r,w x)=0 := setIntegral_eq_zero_of_forall_eq_zero hzeroB
    rw [hIB,zero_div]
    positivity

#print axioms relativeA1_weak_reverse_holder_real

end Cantor.InverseSpectral.DirectCauchy
