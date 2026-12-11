module

public import Cantor.InverseSpectral.Comb.LocalStieltjesRepresentation
public import Cantor.InverseSpectral.Comb.TransitionEndpoint

/-! # Actual endpoint bounds from local Stieltjes boundary limits

Positive real support makes the real resolvent nonnegative on the
positive imaginary axis. An actual upper limit zero at the origin thus
forces the additive constant nonpositive. To the right of all support,
the actual boundary resolvent is nonpositive. One-sided continuity of
that ordinary real boundary branch gives the endpoint estimate.
No global continuous transition inverse is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Complex Filter MeasureTheory Set TauCeti UpperHalfPlane
open scoped Topology

theorem stieltjes_constant_nonpos_of_origin_limit {F : ℂ → ℂ} {mu : Measure ℝ}
    [IsFiniteMeasure mu] {alpha : ℝ}
    (hrep : ∀z∈upperHalfPlaneSet,F z = (alpha:ℂ)+z+resolventTransform mu z)
    (hleft : mu (Iio (0:ℝ)) = 0)
    (hzero : Tendsto F (𝓝[upperHalfPlaneSet] (0:ℂ)) (𝓝 0)) : alpha ≤ 0 := by
  have hae : ∀ᵐt : ℝ ∂mu,0 ≤ t := by
    have h : ∀ᵐt : ℝ ∂mu,t ∉ Iio (0:ℝ) := by
      rw [ae_iff]
      simpa only [not_not,Set.setOf_mem_eq] using hleft
    filter_upwards [h] with t ht
    exact le_of_not_gt ht
  have hbound (y : ℝ) (hy : 0 < y) : alpha ≤ (F ((y:ℂ)*I)).re := by
    have hsupport : (y:ℂ)*I ∉ algebraMap ℝ ℂ '' mu.support := by
      rintro ⟨t,_,heq⟩
      change (t:ℂ) = (y:ℂ)*I at heq
      have him := congrArg Complex.im heq
      simp only [Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re] at him
      exact hy.ne' him.symm
    have hi := integrable_resolvent (μ:=mu) hsupport
    have hnonneg : 0 ≤ (resolventTransform mu ((y:ℂ)*I)).re := by
      have hswap : (resolventTransform mu ((y:ℂ)*I)).re =
          ∫t : ℝ,(resolvent (R:=ℝ) ((y:ℂ)*I) t).re ∂mu := by
        rw [resolventTransform_apply]
        simpa only [Complex.reCLM_apply,Function.comp_def] using!
          (Complex.reCLM.integral_comp_comm hi).symm
      rw [hswap]
      apply integral_nonneg_of_ae
      filter_upwards [hae] with t ht
      rw [Complex.resolvent_real_eq_inv,Complex.inv_re]
      apply div_nonneg
      · simpa only [Complex.sub_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
          neg_zero,sub_zero] using ht
      · exact Complex.normSq_nonneg _
    have hr := congrArg Complex.re (hrep ((y:ℂ)*I) (by simpa using hy))
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero] at hr
    linarith
  have harg : Tendsto (fun y : ℝ => (y:ℂ)*I) (𝓝[>] 0)
      (𝓝[upperHalfPlaneSet] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun y : ℝ => (y:ℂ)*I) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      change 0 < ((y:ℂ)*I).im
      simpa using hy
  have hlim : Tendsto (fun y : ℝ => (F ((y:ℂ)*I)).re) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    simpa only [Complex.zero_re,Function.comp_def] using!
      (Complex.continuous_re.tendsto (0:ℂ)).comp (hzero.comp harg)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact hbound y hy

theorem stieltjes_local_right_boundary_le {F : ℂ → ℂ} {mu : Measure ℝ}
    [IsFiniteMeasure mu] {alpha X x v : ℝ}
    (hrep : ∀z∈upperHalfPlaneSet,F z = (alpha:ℂ)+z+resolventTransform mu z)
    (halpha : alpha ≤ 0) (hright : mu (Ioi X) = 0) (hx : X < x)
    (hlim : Tendsto F (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (v:ℂ))) : v ≤ x := by
  have hgap : mu (Ioo ((X+x)/2) (x+1)) = 0 :=
    measure_mono_null (fun t ht => lt_of_le_of_lt (by linarith : X ≤ (X+x)/2) ht.1) hright
  have hxgap : x ∈ Ioo ((X+x)/2) (x+1) := by constructor <;> linarith
  have hxs := complex_not_mem_image_support (not_mem_support_of_null_gap hgap hxgap)
  have hi := integrable_resolvent (μ:=mu) hxs
  have hae : ∀ᵐt : ℝ ∂mu,t ≤ X := by
    have h : ∀ᵐt : ℝ ∂mu,t ∉ Ioi X := by
      rw [ae_iff]
      simpa only [not_not,Set.setOf_mem_eq] using hright
    filter_upwards [h] with t ht
    exact le_of_not_gt ht
  have hnonpos : (resolventTransform mu (x:ℂ)).re ≤ 0 := by
    rw [re_resolventTransform_real_eq_integral hi]
    apply integral_nonpos_of_ae
    filter_upwards [hae] with t ht
    exact inv_nonpos.mpr (by linarith)
  have hc : ContinuousAt (fun z : ℂ => (alpha:ℂ)+z+resolventTransform mu z) (x:ℂ) :=
    (continuousAt_const.add continuousAt_id).add (hasDerivAt_resolventTransform (μ:=mu) (x:ℂ) hxs).continuousAt
  have hlim' : Tendsto F (𝓝[upperHalfPlaneSet] (x:ℂ))
      (𝓝 ((alpha:ℂ)+(x:ℂ)+resolventTransform mu (x:ℂ))) := by
    apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hrep z hz).symm
  have heq := congrArg Complex.re (tendsto_nhds_unique hlim hlim')
  simp only [Complex.ofReal_re,Complex.add_re] at heq
  linarith

theorem stieltjes_right_endpoint_limit_le {F : ℂ → ℂ} {B : ℝ → ℝ} {mu : Measure ℝ}
    [IsFiniteMeasure mu] {alpha X v : ℝ}
    (hrep : ∀z∈upperHalfPlaneSet,F z = (alpha:ℂ)+z+resolventTransform mu z)
    (halpha : alpha ≤ 0) (hright : mu (Ioi X) = 0)
    (hlim : ∀x : ℝ,X < x → Tendsto F (𝓝[upperHalfPlaneSet] (x:ℂ)) (𝓝 (B x:ℂ)))
    (hBlim : Tendsto B (𝓝[>] X) (𝓝 v)) : v ≤ X := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] X) (𝓝 X) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto hBlim hi
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact stieltjes_local_right_boundary_le hrep halpha hright hx (hlim x hx)

#print axioms stieltjes_constant_nonpos_of_origin_limit
#print axioms stieltjes_local_right_boundary_le
#print axioms stieltjes_right_endpoint_limit_le

end Cantor.InverseSpectral.Comb
