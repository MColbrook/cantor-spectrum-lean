module

public import Cantor.InverseSpectral.Comb.GapResolvent
public import Mathlib.Topology.Order.DenselyOrdered

/-! # The right endpoint does not move to the right under a zero-normalized transition

For a genuine finite Stieltjes representation with charge in `[0,X]`,
continuity and the actual value at zero force the additive constant to
be nonpositive. The transform is nonpositive to the right of its charge.
Thus the continuous boundary value at `X` is at most `X`. This is the
endpoint estimate used in the corrected gap-budget argument.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Complex Filter MeasureTheory Set TauCeti UpperHalfPlane
open scoped Topology

theorem re_resolventTransform_real_eq_integral {mu : Measure ℝ} {x : ℝ}
    (hint : Integrable (resolvent (R:=ℝ) (x:ℂ)) mu) :
    (resolventTransform mu (x:ℂ)).re = ∫ t : ℝ, (t-x)⁻¹ ∂mu := by
  rw [resolventTransform_apply]
  simpa only [Complex.reCLM_apply, Function.comp_def, resolvent_real_boundary,
    Complex.ofReal_re] using! (Complex.reCLM.integral_comp_comm hint).symm

theorem stieltjes_transition_constant_nonpos {F : ℂ → ℂ} {mu : Measure ℝ}
    [IsFiniteMeasure mu] {alpha : ℝ}
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.im}) (hF0 : F 0 = 0)
    (hrep : ∀ z ∈ upperHalfPlaneSet, F z = (alpha:ℂ)+z+resolventTransform mu z)
    (hnull : mu (Iio 0) = 0) : alpha ≤ 0 := by
  have hae : ∀ᵐ t : ℝ ∂mu, t ∉ Iio (0:ℝ) := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using hnull
  have hbound (x : ℝ) (hx : x < 0) : alpha ≤ (F (x:ℂ)).re-x := by
    have hgap : mu (Ioo (x-1) (x/2)) = 0 :=
      measure_mono_null (fun t ht => lt_of_lt_of_le ht.2 (by linarith : x/2 ≤ 0)) hnull
    have hxgap : x ∈ Ioo (x-1) (x/2) := by constructor <;> linarith
    have hxs := complex_not_mem_image_support (not_mem_support_of_null_gap hgap hxgap)
    have hi := integrable_resolvent (μ:=mu) hxs
    have hnonneg : 0 ≤ (resolventTransform mu (x:ℂ)).re := by
      rw [re_resolventTransform_real_eq_integral hi]
      apply integral_nonneg_of_ae
      filter_upwards [hae] with t ht
      exact inv_nonneg.mpr (by have ht' : 0 ≤ t := le_of_not_gt ht; linarith)
    have hb := boundary_eq_stieltjes_representation_of_gap
      (beta:=1) hFc (by simpa only [Complex.ofReal_one, one_mul] using hrep) hgap hxgap
    have hb' := congrArg Complex.re hb
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.ofReal_im, mul_one, one_mul, zero_mul, mul_zero, sub_zero] at hb'
    linarith
  have hc : Continuous (fun x : ℝ => (F (x:ℂ)).re-x) :=
    (Complex.continuous_re.comp (hFc.comp_continuous Complex.continuous_ofReal (by simp))).sub continuous_id
  have hlim : Tendsto (fun x : ℝ => (F (x:ℂ)).re-x) (𝓝[<] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero, hF0, Complex.zero_re, sub_zero] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact hbound x hx

theorem stieltjes_transition_right_endpoint_le {F : ℂ → ℂ} {mu : Measure ℝ}
    [IsFiniteMeasure mu] {alpha X : ℝ}
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.im}) (hF0 : F 0 = 0)
    (hrep : ∀ z ∈ upperHalfPlaneSet, F z = (alpha:ℂ)+z+resolventTransform mu z)
    (hleft : mu (Iio 0) = 0) (hright : mu (Ioi X) = 0) :
    (F (X:ℂ)).re ≤ X := by
  have halpha := stieltjes_transition_constant_nonpos hFc hF0 hrep hleft
  have hae : ∀ᵐ t : ℝ ∂mu, t ∉ Ioi X := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using hright
  have hbound (x : ℝ) (hx : X < x) : (F (x:ℂ)).re ≤ x := by
    have hgap : mu (Ioo ((X+x)/2) (x+1)) = 0 :=
      measure_mono_null (fun t ht => lt_of_le_of_lt (by linarith : X ≤ (X+x)/2) ht.1) hright
    have hxgap : x ∈ Ioo ((X+x)/2) (x+1) := by constructor <;> linarith
    have hxs := complex_not_mem_image_support (not_mem_support_of_null_gap hgap hxgap)
    have hi := integrable_resolvent (μ:=mu) hxs
    have hnonpos : (resolventTransform mu (x:ℂ)).re ≤ 0 := by
      rw [re_resolventTransform_real_eq_integral hi]
      apply integral_nonpos_of_ae
      filter_upwards [hae] with t ht
      exact inv_nonpos.mpr (by have ht' : t ≤ X := le_of_not_gt ht; linarith)
    have hb := boundary_eq_stieltjes_representation_of_gap
      (beta:=1) hFc (by simpa only [Complex.ofReal_one, one_mul] using hrep) hgap hxgap
    have hb' := congrArg Complex.re hb
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.ofReal_im, mul_one, one_mul, zero_mul, mul_zero, sub_zero] at hb'
    linarith
  have hc : Continuous (fun x : ℝ => (F (x:ℂ)).re) :=
    Complex.continuous_re.comp (hFc.comp_continuous Complex.continuous_ofReal (by simp))
  have hlimF : Tendsto (fun x : ℝ => (F (x:ℂ)).re) (𝓝[>] X) (𝓝 (F (X:ℂ)).re) :=
    (hc.tendsto X).mono_left nhdsWithin_le_nhds
  have hlimId : Tendsto (fun x : ℝ => x) (𝓝[>] X) (𝓝 X) :=
    (continuous_id.tendsto X).mono_left nhdsWithin_le_nhds
  have hevent : ∀ᶠ x : ℝ in 𝓝[>] X, (F (x:ℂ)).re ≤ x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hbound x hx
  exact le_of_tendsto_of_tendsto hlimF hlimId hevent

#print axioms re_resolventTransform_real_eq_integral
#print axioms stieltjes_transition_constant_nonpos
#print axioms stieltjes_transition_right_endpoint_le

end Cantor.InverseSpectral.Comb
