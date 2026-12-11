module

public import Cantor.InverseSpectral.InfiniteAbel.CauchyGapZeros
public import Mathlib.Analysis.Calculus.DSlope

/-! # The removable Cauchy zero has a genuinely positive reduced factor

For CT(z)=integral(s-z)^(-1), the real derivative is positive. Thus the
reduced factor CT(t)/(t-c) is positive, including t=c by its actual
derivative. This fixes the sign convention used in node recovery.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Set TauCeti
open Cantor.InverseSpectral.Comb Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem continuousAt_reduced_cauchy_zero {mu : Measure ℝ} [IsFiniteMeasure mu]
    {a b c t : ℝ} (hnull : mu (Ioo a b)=0)
    (hc : c∈Ioo a b) (ht : t∈Ioo a b) :
    ContinuousAt (dslope (resolventTransform mu) (c:ℂ)) (t:ℂ) := by
  have hd := hasDerivAt_resolventTransform (μ:=mu) (t:ℂ)
    (complex_not_mem_image_support (not_mem_support_of_null_gap hnull ht))
  by_cases heq : t=c
  · subst t
    exact continuousAt_dslope_same.mpr hd.differentiableAt
  · exact (continuousAt_dslope_of_ne (by exact_mod_cast heq)).mpr hd.continuousAt

theorem reduced_cauchy_zero_real_pos {mu : Measure ℝ} [IsFiniteMeasure mu]
    (hmu : mu≠0) {a b c t : ℝ} (hnull : mu (Ioo a b)=0)
    (hc : c∈Ioo a b) (ht : t∈Ioo a b) (hzero : resolventTransform mu (c:ℂ)=0) :
    0<(dslope (resolventTransform mu) (c:ℂ) (t:ℂ)).re := by
  by_cases heq : t=c
  · subst t
    rw [dslope_same]
    exact real_deriv_resolventTransform_pos_of_gap hmu hnull hc
  · have hm := strictMonoOn_real_resolventTransform_of_gap hmu hnull
    have hid := congrArg Complex.re
      (sub_smul_dslope (resolventTransform mu) (c:ℂ) (t:ℂ))
    simp only [smul_eq_mul,mul_re,sub_re,sub_im,ofReal_re,ofReal_im,sub_zero,
      sub_self,zero_mul,hzero,zero_re] at hid
    rcases lt_or_gt_of_ne heq with htc|hct
    · have hlt := hm ht hc htc
      change (resolventTransform mu (t:ℂ)).re<(resolventTransform mu (c:ℂ)).re at hlt
      rw [hzero,zero_re] at hlt
      nlinarith
    · have hgt := hm hc ht hct
      change (resolventTransform mu (c:ℂ)).re<(resolventTransform mu (t:ℂ)).re at hgt
      rw [hzero,zero_re] at hgt
      nlinarith

theorem mul_reduced_cauchy_zero {mu : Measure ℝ} {c : ℝ}
    (hzero : resolventTransform mu (c:ℂ)=0) (z : ℂ) :
    (z-(c:ℂ))*dslope (resolventTransform mu) (c:ℂ) z=resolventTransform mu z := by
  simpa only [smul_eq_mul,hzero,sub_zero] using
    sub_smul_dslope (resolventTransform mu) (c:ℂ) z

#print axioms continuousAt_reduced_cauchy_zero
#print axioms reduced_cauchy_zero_real_pos
#print axioms mul_reduced_cauchy_zero

end Cantor.InverseSpectral.DirectCauchy
