module

public import Cantor.InverseSpectral.FinitePickLift
public import Cantor.InverseSpectral.FiniteCriticalMoment
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # The actual derivative and first correction of the finite Pick lift -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral

open Bornology Complex Filter Set UpperHalfPlane
open scoped BigOperators Topology

theorem sq_cpow_neg_half_of_re_pos {w : ℂ} (hw : 0<w.re) :
    (w^2)^((-1/2:ℝ):ℂ)=w⁻¹ := by
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  have h := Complex.cpow_nat_mul' (x:=w) (n:=2) (by norm_num;linarith [harg.1])
    (by norm_num;linarith [harg.2]) ((-1/2:ℝ):ℂ)
  norm_num at h
  have hexp : ((-1/2:ℝ):ℂ)=(-(1/2):ℂ) := by push_cast;ring
  rw [hexp]
  simpa only [Complex.cpow_neg_one] using h.symm

def pickAsymptoticRay (n : ℕ) : ℂ := (((n:ℝ)+1):ℂ)*(1+I)

@[simp] theorem pickAsymptoticRay_re (n : ℕ) : (pickAsymptoticRay n).re=(n:ℝ)+1 := by
  simp [pickAsymptoticRay]

@[simp] theorem pickAsymptoticRay_im (n : ℕ) : (pickAsymptoticRay n).im=(n:ℝ)+1 := by
  simp [pickAsymptoticRay]

theorem tendsto_pickAsymptoticRay_cobounded : Tendsto pickAsymptoticRay atTop (cobounded ℂ) := by
  rw [←tendsto_norm_atTop_iff_cobounded]
  have him : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n:ℝ)≤(n:ℝ)+1 by linarith)
      tendsto_natCast_atTop_atTop
  apply tendsto_atTop_mono _ him
  intro n
  simpa only [pickAsymptoticRay_im] using
    (le_abs_self (pickAsymptoticRay n).im).trans (Complex.abs_im_le_norm _)

theorem tendsto_sq_pickAsymptoticRay :
    Tendsto (fun n => (pickAsymptoticRay n)^2) atTop
      (cobounded ℂ⊓𝓟 upperHalfPlaneSet) := by
  apply tendsto_inf.mpr
  constructor
  · rw [←tendsto_norm_atTop_iff_cobounded]
    have hn := tendsto_norm_cobounded_atTop.comp tendsto_pickAsymptoticRay_cobounded
    have hp := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2)).comp hn
    simpa only [Function.comp_def,Real.rpow_two,norm_pow] using hp
  · apply tendsto_principal.mpr
    apply Filter.Eventually.of_forall
    intro n
    change 0<((pickAsymptoticRay n)^2).im
    simp only [pow_two,Complex.mul_im,pickAsymptoticRay_re,pickAsymptoticRay_im]
    positivity

namespace Realization.FiniteGapData

variable {N : ℕ} (D : FiniteGapData N)

theorem hasDerivAt_finitePickLift_of_re_pos {w : ℂ} (hwre : 0<w.re) (hwim : 0<w.im) :
    HasDerivAt D.finitePickLift (2*w*D.criticalDifferential (w^2)) w := by
  have hsq : 0<(w^2).im := by
    simpa only [pow_two,Complex.mul_im] using add_pos (mul_pos hwre hwim) (mul_pos hwim hwre)
  have hpow : HasDerivAt (fun z : ℂ => z^2) (2*w) w := by
    simpa using! (hasDerivAt_id w).pow 2
  have hraw : HasDerivAt (fun z : ℂ => D.finiteQuasimomentumExtension (z^2))
      (D.criticalDifferential (w^2)*(2*w)) w := by
    simpa using! (D.hasDerivAt_finiteQuasimomentumExtension hsq).comp (h:=fun z : ℂ => z^2) w hpow
  have heq : D.finitePickLift =ᶠ[𝓝 w] (fun z => D.finiteQuasimomentumExtension (z^2)) := by
    filter_upwards [isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hwre] with z hz
    exact D.finitePickLift_of_re_nonneg hz.le
  convert hraw.congr_of_eventuallyEq heq using 1
  ring

theorem tendsto_finitePickLift_derivative_first_correction :
    Tendsto (fun n => (pickAsymptoticRay n)^2*(deriv D.finitePickLift (pickAsymptoticRay n)-1))
      atTop (𝓝 (-(D.criticalFirstMoment:ℂ))) := by
  have h := D.tendsto_criticalDifferential_first_correction.comp tendsto_sq_pickAsymptoticRay
  apply h.congr
  intro n
  have hre : 0<(pickAsymptoticRay n).re := by rw [pickAsymptoticRay_re];positivity
  have him : 0<(pickAsymptoticRay n).im := by rw [pickAsymptoticRay_im];positivity
  simp only [Function.comp_apply]
  rw [(D.hasDerivAt_finitePickLift_of_re_pos hre him).deriv,sq_cpow_neg_half_of_re_pos hre]
  simp only [div_inv_eq_mul]
  ring

end Realization.FiniteGapData

#print axioms sq_cpow_neg_half_of_re_pos
#print axioms pickAsymptoticRay_re
#print axioms pickAsymptoticRay_im
#print axioms tendsto_pickAsymptoticRay_cobounded
#print axioms tendsto_sq_pickAsymptoticRay
#print axioms Realization.FiniteGapData.hasDerivAt_finitePickLift_of_re_pos
#print axioms Realization.FiniteGapData.tendsto_finitePickLift_derivative_first_correction

end Cantor.InverseSpectral
