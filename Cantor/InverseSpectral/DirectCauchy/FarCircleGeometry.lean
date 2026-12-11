module

public import Cantor.InverseSpectral.DirectCauchy.DenjoySimilarity

/-! # Exact near-real geometry of the far comparison circle

On the radius-two circle, a sufficiently small upper height places the
point inside one of the two small boundary-Harnack query disks. Their
larger source disks remain outside the inner real interval.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set

theorem near_real_far_circle {z : ℂ} (hn : ‖z‖=2) (hy0 : 0 ≤ z.im)
    (hy : z.im ≤ (1/2048 : ℝ)) :
    z ∈ closedBall (2 : ℂ) (1/512) ∨ z ∈ closedBall (-2 : ℂ) (1/512) := by
  have hs := Complex.sq_norm_sub_sq_re z
  rw [hn] at hs
  have hr : -2 ≤ z.re ∧ z.re ≤ 2 := by
    have h := abs_re_le_norm z
    rw [hn] at h
    exact abs_le.mp h
  have hy2 : z.im^2 ≤ 2*z.im := by nlinarith
  by_cases hre : 0 ≤ z.re
  · have he : |z.re-2| ≤ z.im := by
      rw [abs_of_nonpos (by linarith)]
      nlinarith [mul_nonneg hre (sub_nonneg.mpr hr.2)]
    have h := Complex.norm_le_abs_re_add_abs_im (z-(2 : ℂ))
    norm_num at h
    rw [abs_of_nonneg hy0] at h
    exact Or.inl (mem_closedBall.mpr (by rw [dist_eq_norm]; linarith))
  · have hren : z.re ≤ 0 := (lt_of_not_ge hre).le
    have he : |z.re+2| ≤ z.im := by
      rw [abs_of_nonneg (by linarith)]
      nlinarith [mul_nonneg (neg_nonneg.mpr hren) (show 0 ≤ z.re+2 from by linarith)]
    have h := Complex.norm_le_abs_re_add_abs_im (z-(-2 : ℂ))
    norm_num at h
    rw [abs_of_nonneg hy0] at h
    exact Or.inr (mem_closedBall.mpr (by rw [dist_eq_norm,sub_neg_eq_add]; linarith))

theorem far_source_ball_avoids_inner_interval {c : ℝ} (hc : |c|=2)
    {z : ℂ} (hz : z ∈ ball (c : ℂ) (1/2)) : (1/2 : ℝ) ≤ |z.re| := by
  have hd : ‖z-(c : ℂ)‖ < (1/2 : ℝ) := by simpa only [mem_ball,dist_eq_norm] using hz
  have hproj : |z.re-c| ≤ ‖z-(c : ℂ)‖ := by
    simpa only [Complex.sub_re,Complex.ofReal_re] using abs_re_le_norm (z-(c : ℂ))
  have ht := abs_add_le (c-z.re) z.re
  rw [sub_add_cancel,hc,abs_sub_comm] at ht
  linarith

#print axioms near_real_far_circle
#print axioms far_source_ball_avoids_inner_interval

end Cantor.InverseSpectral.DirectCauchy
