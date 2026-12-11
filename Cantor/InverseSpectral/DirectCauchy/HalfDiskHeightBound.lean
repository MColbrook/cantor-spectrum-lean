module

public import Cantor.InverseSpectral.DirectCauchy.TangentDiskHarnack
public import TauCeti.Analysis.PDE.Harnack.Basic

/-! # A genuine universal inverse-height harmonic bound

Only a fixed compact Harnack comparison and the actual tangent-disk
kernel estimate are used. The constant is independent of the function
and of any real carrier. This is a supporting estimate, not the boundary
Harnack ratio theorem.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set TauCeti InnerProductSpace
open scoped Topology

theorem exists_uniform_halfDisk_height_bound :
    ∃A : ℝ, 1 ≤ A ∧ ∀u : ℂ → ℝ,
      HarmonicOnNhd u (UpperHalfPlane.upperHalfPlaneSet ∩ ball 0 2) →
      ContinuousOn u (closedBall 0 2) →
      (∀z ∈ closedBall (0 : ℂ) 2, 0 ≤ u z) →
      ∀z ∈ UpperHalfPlane.upperHalfPlaneSet ∩ ball (0 : ℂ) 1, z.im * u z ≤ A * u I := by
  let U : Set ℂ := UpperHalfPlane.upperHalfPlaneSet ∩ ball 0 2
  let K : Set ℂ := closedBall 0 (3/2) ∩ {z | 1/4 ≤ z.im}
  have hUo : IsOpen U := UpperHalfPlane.isOpen_upperHalfPlaneSet.inter isOpen_ball
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball (0 : ℂ) 2)).isPreconnected
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) (3/2)).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  have hKU : K ⊆ U := by
    rintro z ⟨hz, hy⟩
    refine ⟨?_, ?_⟩
    · change 0 < z.im
      change (1/4 : ℝ) ≤ z.im at hy
      linarith
    · rw [mem_ball_zero_iff]
      have hzn : ‖z‖ ≤ 3/2 := mem_closedBall_zero_iff.mp hz
      linarith
  have hIK : I ∈ K := by norm_num [K]
  obtain ⟨C, hC, hcomp⟩ := hK.harnack_inequality hUo hUc hKU
  refine ⟨C+1, by linarith, ?_⟩
  intro u hu huc hn z hz
  have hnU : ∀w ∈ U, 0 ≤ u w := fun w hw => hn w (ball_subset_closedBall hw.2)
  have hnI : 0 ≤ u I := hn I (by norm_num)
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.2
  have hzy : 0 < z.im := hz.1
  have hzy1 : z.im ≤ 1 := (im_le_norm z).trans hzn.le
  have hlast : C * u I ≤ (C+1) * u I := by nlinarith
  by_cases hy : z.im ≤ 1/2
  · let c : ℂ := (z.re : ℂ) + (1/2 : ℂ)*I
    have hxr : |z.re| ≤ 1 := (abs_re_le_norm z).trans hzn.le
    have hcK : c ∈ K := by
      refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
      · calc
          _ ≤ ‖(z.re : ℂ)‖ + ‖(1/2 : ℂ)*I‖ := norm_add_le _ _
          _ = |z.re| + 1/2 := by simp only [norm_mul, norm_I, mul_one, norm_div,
              norm_one, norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ _ := by linarith
      · change 1/4 ≤ ((z.re : ℂ) + (1/2 : ℂ)*I).im
        norm_num
    have hv := tangent_disk_vertical_harnack hu huc hn hxr hzy hy
    have hv' : u z ≤ u c / z.im := by
      simpa only [c, Complex.re_add_im] using! hv
    have hm : z.im * u z ≤ u c := by
      simpa only [mul_comm] using (le_div_iff₀ hzy).mp hv'
    exact hm.trans ((hcomp u hu hnU c hcK I hIK).trans hlast)
  · have hzK : z ∈ K := by
      refine ⟨mem_closedBall_zero_iff.mpr (hzn.le.trans (by norm_num)), ?_⟩
      change 1/4 ≤ z.im
      linarith [lt_of_not_ge hy]
    have hnz : 0 ≤ u z := hn z (ball_subset_closedBall (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hz.2))
    have hm : z.im * u z ≤ u z := by nlinarith
    exact hm.trans ((hcomp u hu hnU z hzK I hIK).trans hlast)

#print axioms exists_uniform_halfDisk_height_bound

end Cantor.InverseSpectral.DirectCauchy
