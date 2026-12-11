module

public import Cantor.Operators.FiniteMartinInfinity

/-! # Exact free Martin formula and vanishing real-ray root shifts

Both principal roots have imaginary parts of the same sign. Hence the
norm of their sum dominates the norm of the unshifted root. The actual
factorization of their square difference proves additive decay at planar
infinity, including both sides of the removed real ray.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem norm_upperFold (z : ℂ) : ‖upperFold z‖=‖z‖ := by
  by_cases him : 0≤z.im
  · rw [upperFold_of_im_nonneg him]
  · rw [upperFold_of_im_nonpos (le_of_not_ge him),norm_conj]

theorem freeMartin_eq_rayRoot_re (z : ℂ) : freeMartin z=(rayRoot 0 z).re := by
  rw [freeMartin,Complex.sqrt,Complex.cpow_inv_two_im_eq_sqrt (upperFold_im_nonneg z),rayRoot_re]
  rw [norm_upperFold]
  simp only [upperFold,add_re,ofReal_re,mul_I_re,ofReal_im,ofReal_zero,neg_zero,add_zero,zero_sub,norm_neg]

theorem rayRoot_im_mul_nonneg (B C : ℝ) (z : ℂ) :
    0≤(rayRoot B z).im*(rayRoot C z).im := by
  by_cases him : z.im≤0
  · apply mul_nonneg
    · exact sqrt_im_nonneg_of_im_nonneg (by simpa only [sub_im,ofReal_im,zero_sub] using neg_nonneg.mpr him)
    · exact sqrt_im_nonneg_of_im_nonneg (by simpa only [sub_im,ofReal_im,zero_sub] using neg_nonneg.mpr him)
  · have hB : ((B:ℂ)-z).im<0 := by simp only [sub_im,ofReal_im,zero_sub];linarith
    have hC : ((C:ℂ)-z).im<0 := by simp only [sub_im,ofReal_im,zero_sub];linarith
    unfold rayRoot
    rw [Complex.sqrt,Complex.cpow_inv_two_im_eq_neg_sqrt hB,
      Complex.sqrt,Complex.cpow_inv_two_im_eq_neg_sqrt hC]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.sqrt_nonneg _))
      (neg_nonpos.mpr (Real.sqrt_nonneg _))

theorem norm_rayRoot_sum_ge (B C : ℝ) (z : ℂ) :
    ‖rayRoot C z‖≤‖rayRoot B z+rayRoot C z‖ := by
  have hRe : 0≤(rayRoot B z).re*(rayRoot C z).re :=
    mul_nonneg (rayRoot_re_nonneg B z) (rayRoot_re_nonneg C z)
  have hIm := rayRoot_im_mul_nonneg B C z
  have heq : ‖rayRoot B z+rayRoot C z‖^2=
      ‖rayRoot B z‖^2+‖rayRoot C z‖^2+
        2*((rayRoot B z).re*(rayRoot C z).re+(rayRoot B z).im*(rayRoot C z).im) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im]
    ring
  nlinarith [norm_nonneg (rayRoot C z),norm_nonneg (rayRoot B z+rayRoot C z),sq_nonneg ‖rayRoot B z‖]

theorem tendsto_rayRoot_zero_norm_atTop :
    Tendsto (fun z : ℂ=>‖rayRoot 0 z‖) (cobounded ℂ) atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (b^2)] with z hz
  have hs : ‖rayRoot 0 z‖^2=‖z‖ := by simpa only [ofReal_zero,zero_sub,norm_neg] using norm_rayRoot_sq 0 z
  nlinarith [norm_nonneg (rayRoot 0 z)]

theorem tendsto_rayRoot_sub_rayRoot_zero (B : ℝ) :
    Tendsto (fun z=>rayRoot B z-rayRoot 0 z) (cobounded ℂ) (𝓝 0) := by
  have hnorm : Tendsto (fun z=>‖rayRoot B z+rayRoot 0 z‖) (cobounded ℂ) atTop :=
    tendsto_atTop_mono (fun z=>norm_rayRoot_sum_ge B 0 z) tendsto_rayRoot_zero_norm_atTop
  have hc : Tendsto (fun z=>rayRoot B z+rayRoot 0 z) (cobounded ℂ) (cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.mp hnorm
  have hi := (tendsto_inv₀_cobounded.comp hc).const_mul (B:ℂ)
  simp only [mul_zero] at hi
  apply hi.congr'
  filter_upwards [hnorm.eventually_gt_atTop 0] with z hz
  have hne : rayRoot B z+rayRoot 0 z≠0 := norm_pos_iff.mp hz
  have hmul : (rayRoot B z-rayRoot 0 z)*(rayRoot B z+rayRoot 0 z)=(B:ℂ) := by
    calc
      _ = (rayRoot B z)^2-(rayRoot 0 z)^2 := by ring
      _ = _ := by rw [rayRoot_sq,rayRoot_sq];simp
  dsimp only [Function.comp_apply]
  symm
  simpa only [div_eq_mul_inv] using (eq_div_iff hne).mpr hmul

#print axioms norm_upperFold
#print axioms freeMartin_eq_rayRoot_re
#print axioms rayRoot_im_mul_nonneg
#print axioms norm_rayRoot_sum_ge
#print axioms tendsto_rayRoot_zero_norm_atTop
#print axioms tendsto_rayRoot_sub_rayRoot_zero

end Cantor.Operators

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter Set TauCeti
open Cantor.Operators
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem tendsto_finiteMartin_sub_rayMartin (B : ℝ) :
    Tendsto (fun z=>D.finiteMartin z-(rayRoot B z).re) (cobounded ℂ) (𝓝 0) := by
  have hd : Tendsto (fun z=>(rayRoot B z).re-(rayRoot 0 z).re) (cobounded ℂ) (𝓝 0) := by
    have hsource := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_rayRoot_sub_rayRoot_zero B)
    have heq : (Complex.re∘fun z=>rayRoot B z-rayRoot 0 z)=
        (fun z=>(rayRoot B z).re-(rayRoot 0 z).re) := by
      funext z
      exact Complex.sub_re _ _
    rw [heq] at hsource
    simpa only [Complex.zero_re] using hsource
  have h := D.tendsto_finiteMartin_sub_freeMartin.sub hd
  simp only [sub_zero] at h
  convert! h using 1
  funext z
  rw [freeMartin_eq_rayRoot_re]
  ring

#print axioms tendsto_finiteMartin_sub_rayMartin

end Cantor.InverseSpectral.Realization.FiniteGapData
