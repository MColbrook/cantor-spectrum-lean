module

public import Cantor.InverseSpectral.Comb.TransitionExpansion
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-! # The actual Stieltjes derivative on a charge-free gap

This reuses the support-aware resolvent-transform differentiation theorem
of Mathlib (David Ledvinka, 2026) and its proved support-distance bound.
Consequently the derivative integral is genuinely integrable. A nonzero
positive measure gives a strictly positive real derivative on each
charge-free interval, including measures with atoms elsewhere.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Complex Filter MeasureTheory Set TauCeti
open scoped Topology

theorem not_mem_support_of_null_gap {mu : Measure ℝ} {a b x : ℝ}
    (hnull : mu (Ioo a b) = 0) (hx : x ∈ Ioo a b) : x ∉ mu.support := by
  intro hsupport
  have hpos := (Measure.mem_support_iff_forall x).mp hsupport (Ioo a b)
    (Ioo_mem_nhds hx.1 hx.2)
  exact hpos.ne' hnull

theorem complex_not_mem_image_support {mu : Measure ℝ} {x : ℝ}
    (hx : x ∉ mu.support) : (x:ℂ) ∉ algebraMap ℝ ℂ '' mu.support := by
  rintro ⟨t,ht,heq⟩
  change (t:ℂ) = (x:ℂ) at heq
  have htx : t=x := Complex.ofReal_injective heq
  exact hx (htx ▸ ht)

theorem integrable_sq_resolvent_of_not_mem_support {mu : Measure ℝ}
    [IsFiniteMeasure mu] {z : ℂ} (hz : z ∉ algebraMap ℝ ℂ '' mu.support) :
    Integrable (fun t : ℝ => (resolvent (R:=ℝ) z t)^2) mu := by
  refine Integrable.of_bound (by fun_prop)
    (((Metric.infDist z (algebraMap ℝ ℂ '' mu.support))⁻¹)^2) ?_
  filter_upwards [Measure.support_mem_ae] with t ht
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_resolvent_le_inv_infDist_support hz ht) 2

theorem resolvent_real_boundary (x t : ℝ) :
    resolvent (R:=ℝ) (x:ℂ) t = (((t-x)⁻¹:ℝ):ℂ) := by
  rw [Complex.resolvent_real_eq_inv, ← Complex.ofReal_sub, Complex.ofReal_inv]

theorem real_deriv_resolventTransform_pos_of_gap {mu : Measure ℝ}
    [IsFiniteMeasure mu] (hmu : mu ≠ 0) {a b x : ℝ}
    (hnull : mu (Ioo a b) = 0) (hx : x ∈ Ioo a b) :
    0 < (deriv (resolventTransform mu) (x:ℂ)).re := by
  have hxs := not_mem_support_of_null_gap hnull hx
  have hxc := complex_not_mem_image_support hxs
  have hder := hasDerivAt_resolventTransform (μ:=mu) (x:ℂ) hxc
  have hint := integrable_sq_resolvent_of_not_mem_support (mu:=mu) hxc
  let g : ℝ → ℝ := fun t => ((t-x)⁻¹)^2
  have hreal (t : ℝ) : ((resolvent (R:=ℝ) (x:ℂ) t)^2).re = g t := by
    rw [resolvent_real_boundary, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hgi : Integrable g mu := by
    simpa only [RCLike.re_eq_complex_re, hreal] using! hint.re
  have hgn : (0 : ℝ → ℝ) ≤ g := fun t => sq_nonneg _
  have hsupport : mu (Function.support g) = mu univ := by
    apply measure_congr
    filter_upwards [Measure.support_mem_ae] with t ht
    have htx : t ≠ x := fun heq => hxs (heq ▸ ht)
    simp only [Function.mem_support, mem_univ, iff_true, g]
    exact pow_ne_zero 2 (inv_ne_zero (sub_ne_zero.mpr htx))
  have hpos : 0 < ∫ t, g t ∂mu :=
    (integral_pos_iff_support_of_nonneg hgn hgi).mpr
      (by rw [hsupport]; exact (Measure.measure_univ_pos.mpr hmu))
  rw [hder.deriv]
  have hre : (∫ t, (resolvent (R:=ℝ) (x:ℂ) t)^2 ∂mu).re = ∫ t, g t ∂mu := by
    simpa only [Complex.reCLM_apply, Function.comp_def, hreal] using!
      (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre]
  exact hpos

theorem boundary_eq_stieltjes_representation_of_gap {F : ℂ → ℂ} {mu : Measure ℝ}
    [IsFiniteMeasure mu] {alpha beta a b : ℝ}
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hrep : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F z = (alpha:ℂ)+(beta:ℂ)*z+resolventTransform mu z)
    (hnull : mu (Ioo a b) = 0) {x : ℝ} (hx : x ∈ Ioo a b) :
    F (x:ℂ) = (alpha:ℂ)+(beta:ℂ)*(x:ℂ)+resolventTransform mu (x:ℂ) := by
  have hxs := complex_not_mem_image_support (not_mem_support_of_null_gap hnull hx)
  have hr : ContinuousAt (fun z : ℂ => (alpha:ℂ)+(beta:ℂ)*z+resolventTransform mu z) (x:ℂ) :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add
      (hasDerivAt_resolventTransform (μ:=mu) (x:ℂ) hxs).continuousAt
  have hf : Tendsto F (𝓝[UpperHalfPlane.upperHalfPlaneSet] (x:ℂ)) (𝓝 (F (x:ℂ))) :=
    ((hFc (x:ℂ) (by simp)).mono (by
      intro z hz
      change 0 ≤ z.im
      exact le_of_lt (show 0 < z.im from hz))).tendsto
  have hlim : Tendsto (fun z : ℂ => (alpha:ℂ)+(beta:ℂ)*z+resolventTransform mu z)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] (x:ℂ))
      (𝓝 ((alpha:ℂ)+(beta:ℂ)*(x:ℂ)+resolventTransform mu (x:ℂ))) :=
    hr.tendsto.mono_left nhdsWithin_le_nhds
  have heq : F =ᶠ[𝓝[UpperHalfPlane.upperHalfPlaneSet] (x:ℂ)]
      (fun z => (alpha:ℂ)+(beta:ℂ)*z+resolventTransform mu z) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hrep z hz
  exact tendsto_nhds_unique hf (hlim.congr' heq.symm)

theorem strict_boundary_interval_expansion {F : ℂ → ℂ} {mu : Measure ℝ}
    [IsFiniteMeasure mu] (hmu : mu ≠ 0) {alpha beta a b : ℝ}
    (hab : a < b) (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hrep : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F z = (alpha:ℂ)+(beta:ℂ)*z+resolventTransform mu z)
    (hnull : mu (Ioo a b) = 0) :
    beta*(b-a) < (F (b:ℂ)).re - (F (a:ℂ)).re := by
  have heq (x : ℝ) (hx : x ∈ Ioo a b) :=
    boundary_eq_stieltjes_representation_of_gap hFc hrep hnull hx
  have hder (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun t : ℝ => (F (t:ℂ)).re)
        (beta+(deriv (resolventTransform mu) (x:ℂ)).re) x := by
    have hs := complex_not_mem_image_support (not_mem_support_of_null_gap hnull hx)
    have hr := hasDerivAt_resolventTransform (μ:=mu) (x:ℂ) hs
    have hl : HasDerivAt (fun z : ℂ => (alpha:ℂ)+(beta:ℂ)*z) (beta:ℂ) (x:ℂ) := by
      simpa using ((hasDerivAt_id (x:ℂ)).const_mul (beta:ℂ)).const_add (alpha:ℂ)
    have hc := (hl.add hr).real_of_complex
    have hlocal : (fun t : ℝ => (F (t:ℂ)).re) =ᶠ[𝓝 x]
        (fun t : ℝ => ((alpha:ℂ)+(beta:ℂ)*(t:ℂ)+resolventTransform mu (t:ℂ)).re) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact congrArg Complex.re (heq t ht)
    simpa only [Complex.add_re, Complex.ofReal_re, hr.deriv] using!
      hc.congr_of_eventuallyEq hlocal
  have hcont : ContinuousOn (fun t : ℝ => (F (t:ℂ)).re) (Icc a b) :=
    Complex.continuous_re.comp_continuousOn (hFc.comp Complex.continuous_ofReal.continuousOn
      (fun t _ => by simp))
  obtain ⟨x,hx,hxder⟩ := exists_deriv_eq_slope (fun t : ℝ => (F (t:ℂ)).re) hab hcont
    (fun t ht => (hder t ht).differentiableAt.differentiableWithinAt)
  have hpos := real_deriv_resolventTransform_pos_of_gap hmu hnull hx
  have hgt : beta < deriv (fun t : ℝ => (F (t:ℂ)).re) x := by
    rw [(hder x hx).deriv]
    linarith
  rw [hxder] at hgt
  exact (lt_div_iff₀ (sub_pos.mpr hab)).mp hgt

#print axioms not_mem_support_of_null_gap
#print axioms complex_not_mem_image_support
#print axioms integrable_sq_resolvent_of_not_mem_support
#print axioms resolvent_real_boundary
#print axioms real_deriv_resolventTransform_pos_of_gap
#print axioms boundary_eq_stieltjes_representation_of_gap
#print axioms strict_boundary_interval_expansion

end Cantor.InverseSpectral.Comb
