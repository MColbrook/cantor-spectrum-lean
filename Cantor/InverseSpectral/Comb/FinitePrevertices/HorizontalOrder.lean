module

public import Cantor.InverseSpectral.Comb.FinitePrevertices.VerticalSemigroup
public import Cantor.InverseSpectral.Comb.PickLinearCoefficient
public import Cantor.InverseSpectral.Realization.Boundary.SpectralRealOrder

/-! # Derived horizontal order of arbitrary normalized comb maps

The genuine upward-translation self-maps have linear coefficient one.
Their Nevanlinna inequality differentiates at time zero to give a
nonnegative real part of the reciprocal conformal derivative. This
proves horizontal order, and continuity transfers it to the real
boundary. No boundary order is supplied as a premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem verticalTransition_im_ge {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain)
    (hFas : Tendsto (fun z => F z/z^((1/2:ℝ):ℂ))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1))
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    z.im ≤ (verticalTransition F t z).im := by
  apply pick_im_ge_im_of_normalization (D.differentiableOn_verticalTransition hFd hFU ht)
    (fun w hw => (D.verticalTransition_mem_upper hFU ht hw).le)
    (D.tendsto_verticalTransition_div hFc hFU hFas ht) z hz

theorem conformal_deriv_re_nonneg {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain)
    (hFas : Tendsto (fun z => F z/z^((1/2:ℝ):ℂ))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1))
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : 0 ≤ (deriv F z).re := by
  have hd := D.hasDerivAt_verticalTransition_time_im hFd hFU hz
  have hnonneg : 0 ≤ ((deriv F z)⁻¹).re := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hd.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [zero_add,D.verticalTransition_zero hFU hz,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.le)
      (sub_nonneg.mpr (D.verticalTransition_im_ge hFc hFd hFU hFas ht.le hz))
  have hne := deriv_ne_zero_of_injOn hFd isOpen_upperHalfPlaneSet hFU.injOn hz
  rw [Complex.inv_re] at hnonneg
  have hp := Complex.normSq_pos.mpr hne
  simpa only [div_mul_cancel₀ _ hp.ne'] using mul_nonneg hnonneg hp.le

theorem monotone_re_horizontal {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain)
    (hFas : Tendsto (fun z => F z/z^((1/2:ℝ):ℂ))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1))
    {y : ℝ} (hy : 0 < y) :
    Monotone (fun x : ℝ => (F ((x:ℂ)+(y:ℂ)*I)).re) := by
  have hder (x : ℝ) : HasDerivAt (fun t : ℝ => (F ((t:ℂ)+(y:ℂ)*I)).re)
      (deriv F ((x:ℂ)+(y:ℂ)*I)).re x := by
    have hz : (x:ℂ)+(y:ℂ)*I ∈ upperHalfPlaneSet := by simpa using hy
    have hF := (hFd.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasDerivAt
    have htrans := hF.comp (x:ℂ) ((hasDerivAt_id (x:ℂ)).add_const ((y:ℂ)*I))
    simpa only [mul_one,Function.comp_def,id_eq] using htrans.real_of_complex
  apply monotone_of_deriv_nonneg (fun x => (hder x).differentiableAt)
  intro x
  rw [(hder x).deriv]
  exact D.conformal_deriv_re_nonneg hFc hFd hFU hFas (by simpa using hy)

theorem monotone_re_real_boundary {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain)
    (hFas : Tendsto (fun z => F z/z^((1/2:ℝ):ℂ))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1)) :
    Monotone (fun x : ℝ => (F (x:ℂ)).re) := by
  apply Realization.Boundary.monotone_spectral_real_boundary
    (fun y hy => D.monotone_re_horizontal hFc hFd hFU hFas hy)
  intro x
  exact ((hFc (x:ℂ) (by simp)).mono (fun z hz => (show 0 < z.im from hz).le)).tendsto

#print axioms verticalTransition_im_ge
#print axioms conformal_deriv_re_nonneg
#print axioms monotone_re_horizontal
#print axioms monotone_re_real_boundary

end Cantor.InverseSpectral.Comb.Data
