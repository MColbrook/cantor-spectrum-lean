module

public import Cantor.InverseSpectral.DirectCauchy.RelativeA1ReverseHolder
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Exact extended-average form of the proved weak reverse Holder bound

Actual Bochner integrals on finite real balls are converted to extended
averages. The square-root integrability and the half-power identities are
proved, giving the literal hypothesis of canonical Gehring's lemma.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

theorem real_ball_laverage_ofReal {w : ℝ→ℝ} {y r : ℝ} (hr : 0<r)
    (hw : IntegrableOn w (ball y r)) (hw0 : ∀t,0≤w t) :
    (⨍⁻x in ball y r,ENNReal.ofReal (w x))=
      ENNReal.ofReal ((∫x in ball y r,w x)/(2*r)) := by
  rw [setLAverage_eq,←ofReal_integral_eq_lintegral_ofReal hw (Eventually.of_forall hw0),
    Real.volume_ball,ENNReal.ofReal_div_of_pos (by positivity : 0<2*r)]

theorem real_ball_laverage_half_power {w : ℝ→ℝ} {y r : ℝ} (hr : 0<r)
    (hw : IntegrableOn w (ball y r)) (hw0 : ∀t,0≤w t) :
    (⨍⁻x in ball y r,ENNReal.ofReal (w x)^((1:ℝ)/2))=
      ENNReal.ofReal ((∫x in ball y r,Real.sqrt (w x))/(2*r)) := by
  letI : IsFiniteMeasure (volume.restrict (ball y r)) := isFiniteMeasure_restrict.mpr
    (by rw [Real.volume_ball];exact ENNReal.ofReal_ne_top)
  have hsqrt := integrable_sqrt_of_nonneg_integrable hw (Eventually.of_forall hw0)
  have hfun : (fun x => ENNReal.ofReal (w x)^((1:ℝ)/2))=
      (fun x => ENNReal.ofReal (Real.sqrt (w x))) := by
    funext x
    rw [Real.sqrt_eq_rpow,ENNReal.ofReal_rpow_of_nonneg (hw0 x) (by norm_num)]
  rw [hfun]
  exact real_ball_laverage_ofReal hr hsqrt (fun x => Real.sqrt_nonneg _)

theorem relativeA1_weak_reverse_holder_laverage {K : Set ℝ} {w : ℝ→ℝ} {A kappa y r : ℝ}
    (hK : IsClosed K) (hw : LocallyIntegrable w) (hw0 : ∀t,0≤w t)
    (hzero : ∀t∉K,w t=0) (hA : 0≤A) (hA1 : HasRelativeA1Bound K w A)
    (hk : 0<kappa)
    (hden : ∀a∈K,∀rho : ℝ,0<rho → rho≤1 →
      kappa*rho≤volume.real (K∩ball a rho)) (hr : 0<r) (hr1 : r≤1/3) :
    (⨍⁻x in ball y r,ENNReal.ofReal (w x))≤
      ENNReal.ofReal (48*A/kappa^2)*
        (⨍⁻x in ball y (2*r),ENNReal.ofReal (w x)^((1:ℝ)/2))^2 := by
  have hwi : IntegrableOn w (ball y r) :=
    (hw.integrableOn_isCompact (isCompact_closedBall y r)).mono_set ball_subset_closedBall
  have hw2i : IntegrableOn w (ball y (2*r)) :=
    (hw.integrableOn_isCompact (isCompact_closedBall y (2*r))).mono_set ball_subset_closedBall
  rw [real_ball_laverage_ofReal hr hwi hw0,
    real_ball_laverage_half_power (by positivity : 0<2*r) hw2i hw0]
  have h := ENNReal.ofReal_le_ofReal
    (relativeA1_weak_reverse_holder_real (y:=y) hK hw hw0 hzero hA hA1 hk hden hr hr1)
  have hcoeff : 0≤48*A/kappa^2 := by positivity
  have hroot0 : 0≤(∫x in ball y (2*r),Real.sqrt (w x))/(4*r) :=
    div_nonneg (integral_nonneg (fun _ => Real.sqrt_nonneg _)) (by positivity)
  have hpow : ENNReal.ofReal (((∫x in ball y (2*r),Real.sqrt (w x))/(4*r))^2)=
      ENNReal.ofReal ((∫x in ball y (2*r),Real.sqrt (w x))/(4*r))^2 := by
    simp only [pow_two,ENNReal.ofReal_mul hroot0]
  simpa only [ENNReal.ofReal_mul hcoeff,hpow,show 2*(2*r)=4*r by ring] using! h

#print axioms real_ball_laverage_ofReal
#print axioms real_ball_laverage_half_power
#print axioms relativeA1_weak_reverse_holder_laverage

end Cantor.InverseSpectral.DirectCauchy
