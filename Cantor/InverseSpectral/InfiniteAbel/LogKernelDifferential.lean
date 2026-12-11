module

public import Cantor.InverseSpectral.InfiniteAbel.GreenDifferential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # The exact complex Green differential of the logarithmic kernel

Rotating and normalizing the local logarithm sends its evaluation point
to one in the genuine principal slit plane. Its real part is the actual
log norm up to the exact constant. The proved local-log derivative
identity gives the literal inverse kernel, with the correct sign.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric Set TauCeti
open scoped Topology

theorem complexGreenDifferential_log_norm_sub {a z : ℂ} (hza : z≠a) :
    complexGreenDifferential (fun w : ℂ=>Real.log ‖w-a‖) z=(a-z)⁻¹ := by
  have hn : z-a≠0 := sub_ne_zero.mpr hza
  let L : ℂ → ℂ := fun w=> -Complex.log ((w-a)/(z-a))-(Real.log ‖z-a‖ : ℂ)
  have hQ : HasDerivAt (fun w : ℂ=>(w-a)/(z-a)) (z-a)⁻¹ z := by
    convert! ((hasDerivAt_id z).sub_const a).div_const (z-a) using 1
    simp
  have hSlit : (z-a)/(z-a)∈Complex.slitPlane := by rw [div_self hn];simp [Complex.slitPlane]
  have hLog := hQ.clog hSlit
  have hL : HasDerivAt L (a-z)⁻¹ z := by
    convert! hLog.neg.sub_const (Real.log ‖z-a‖ : ℂ) using 1
    rw [div_self hn]
    rw [show a-z=-(z-a) by ring,inv_neg]
    simp only [div_one]
  have hRe : (fun w=>(L w).re)=ᶠ[𝓝 z] (fun w=> -Real.log ‖w-a‖) := by
    filter_upwards [eventually_ne_nhds hza] with w hw
    dsimp only [L]
    rw [sub_re,neg_re,Complex.log_re,ofReal_re,norm_div,
      Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)) (norm_ne_zero_iff.mpr hn)]
    ring
  exact (deriv_eq_complexGreenDifferential_of_re_eq hL.differentiableAt hRe).symm.trans hL.deriv

#print axioms complexGreenDifferential_log_norm_sub

end Cantor.InverseSpectral.InfiniteAbel
