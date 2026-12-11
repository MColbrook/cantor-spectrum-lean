module

public import Cantor.InverseSpectral.DirectCauchy.RelativeA1Averages
public import TauCeti.MeasureTheory.Integral.Gehring

/-! # Genuine Gehring self-improvement of the derived relative A1 estimate

The actual weak square-root reverse Holder inequality is supplied to
canonical Gehring with exponents one half and one. Its explicit positive
gain and constant are constructed internally. The carrier, real-line
weight, integrals and extended averages retain their literal meanings.
The relative A1 bound remains an explicit supporting hypothesis, to be
proved for the actual harmonic measure by boundary comparison.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set TauCeti
open scoped Topology ENNReal NNReal

theorem radius_lt_of_double_ball_subset_real {y x0 r R : ℝ} (hr : 0<r)
    (hsub : ball y (2*r)⊆ball x0 R) : r<R := by
  have hminus : y-r∈ball y (2*r) := by
    rw [mem_ball,Real.dist_eq,show y-r-y= -r by ring,abs_neg,abs_of_pos hr]
    linarith
  have hplus : y+r∈ball y (2*r) := by
    rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos hr]
    linarith
  have hm := hsub hminus
  have hp := hsub hplus
  rw [mem_ball,Real.dist_eq,abs_lt] at hm hp
  linarith

theorem relativeA1_gehring_gain {K : Set ℝ} {w : ℝ→ℝ} {A kappa : ℝ}
    (hK : IsClosed K) (hwm : Measurable w) (hw : LocallyIntegrable w) (hw0 : ∀t,0≤w t)
    (hzero : ∀t∉K,w t=0) (hA : 0≤A) (hA1 : HasRelativeA1Bound K w A)
    (hk : 0<kappa)
    (hden : ∀a∈K,∀rho : ℝ,0<rho → rho≤1 →
      kappa*rho≤volume.real (K∩ball a rho)) :
    ∃epsilon : ℝ,0<epsilon ∧ ∃C : ℝ≥0,∀x0 R : ℝ,0<R → R≤1/3 →
      (⨍⁻x in ball x0 (R/2),ENNReal.ofReal (w x)^(1+epsilon))≤
        C*(⨍⁻x in ball x0 R,ENNReal.ofReal (w x))^(1+epsilon) := by
  let b : ℝ≥0 := Real.toNNReal (48*A/kappa^2)
  have hbco : (b:ℝ≥0∞)=ENNReal.ofReal (48*A/kappa^2) := rfl
  let epsilon : ℝ := ((1:ℝ)/2)*gehringGain 1 2 (b:ℝ)
  have hgain : 0<gehringGain 1 2 (b:ℝ) := gehringGain_pos 1 (by norm_num)
    (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) b.property)
  have hepsilon : 0<epsilon := mul_pos (by norm_num) hgain
  obtain ⟨C,hC⟩ := exists_setLAverage_rpow_add_le_of_rpow (μ:=volume) (E:=ℝ)
    (s:=((1:ℝ)/2)) (p:=1) (ε:=epsilon)
    (by norm_num) (by norm_num) b hepsilon (by
      simpa only [Module.finrank_self,show (1:ℝ)/((1:ℝ)/2)=2 by norm_num] using! (le_refl epsilon))
  refine ⟨epsilon,hepsilon,C,?_⟩
  intro x0 R hR hR1
  have hf : AEMeasurable (fun x => ENNReal.ofReal (w x)) (volume.restrict (ball x0 R)) :=
    (ENNReal.continuous_ofReal.measurable.comp hwm).aemeasurable
  have hRH : ∀y rho : ℝ,0<rho → ball y (2*rho)⊆ball x0 R →
      (⨍⁻x in ball y rho,ENNReal.ofReal (w x)^((1:ℝ)))≤
        b*(⨍⁻x in ball y (2*rho),ENNReal.ofReal (w x)^((1:ℝ)/2))^((1:ℝ)/((1:ℝ)/2))+
          b*(⨍⁻x in ball y (2*rho),(0:ℝ≥0∞)^((1:ℝ))) := by
    intro y rho hrho hsub
    have hrho1 : rho≤1/3 := (radius_lt_of_double_ball_subset_real hrho hsub).le.trans hR1
    have hbound := relativeA1_weak_reverse_holder_laverage (y:=y) hK hw hw0 hzero hA hA1 hk hden hrho hrho1
    simpa only [ENNReal.rpow_one,show (1:ℝ)/((1:ℝ)/2)=2 by norm_num,
      ENNReal.rpow_two,zero_pow (by norm_num : (1:ℕ)≠0),laverage_zero,mul_zero,add_zero,hbco] using! hbound
  have hbound := hC (f:=fun x => ENNReal.ofReal (w x)) (φ:=fun _ => 0) hf aemeasurable_const hRH
  simpa only [ENNReal.rpow_one,div_one,ENNReal.zero_rpow_of_pos (by linarith : 0<1+epsilon),
    laverage_zero,add_zero] using! hbound

#print axioms radius_lt_of_double_ball_subset_real
#print axioms relativeA1_gehring_gain

end Cantor.InverseSpectral.DirectCauchy
