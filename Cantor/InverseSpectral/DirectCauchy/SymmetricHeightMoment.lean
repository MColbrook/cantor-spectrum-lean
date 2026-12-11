module

public import Cantor.InverseSpectral.DirectCauchy.HalfDiskHeightBound
public import Cantor.InverseSpectral.DirectCauchy.SingularHeightKernel

/-! # A genuine universal half-power area bound

Reflection symmetry transfers the inverse-height estimate to the lower
half-disk. The real line is discarded only using its proved zero area.
The actual integrable height kernel bounds the full half-power moment.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set Filter MeasureTheory TauCeti InnerProductSpace
open scoped Topology ComplexConjugate

theorem exists_uniform_symmetric_sqrt_moment_bound :
    ∃C : ℝ, 1 ≤ C ∧ ∀u : ℂ → ℝ,
      HarmonicOnNhd u (UpperHalfPlane.upperHalfPlaneSet ∩ ball 0 2) →
      ContinuousOn u (closedBall 0 2) →
      (∀z ∈ closedBall (0 : ℂ) 2, 0 ≤ u z) →
      (∀z ∈ closedBall (0 : ℂ) 2, u (conj z) = u z) →
      (∫z in ball (0 : ℂ) 1, Real.sqrt (u z)) ≤ C * Real.sqrt (u I) := by
  obtain ⟨A, hA, hheight⟩ := exists_uniform_halfDisk_height_bound
  let J : ℝ := ∫z in ball (0 : ℂ) 1, halfHeightKernel z
  have hJ : 0 ≤ J := integral_nonneg halfHeightKernel_nonneg
  let C : ℝ := Real.sqrt A * J + 1
  refine ⟨C, by dsimp [C]; nlinarith [mul_nonneg (Real.sqrt_nonneg A) hJ], ?_⟩
  intro u hu huc hn hsym
  have hA0 : 0 ≤ A := by linarith
  have hnI : 0 ≤ u I := hn I (by norm_num)
  have hi : IntegrableOn (fun z => Real.sqrt (u z)) (ball (0 : ℂ) 1) :=
    ((Real.continuous_sqrt.comp_continuousOn huc).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)))
  have hb (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (hzne : z.im ≠ 0) :
      Real.sqrt (u z) ≤ Real.sqrt (A * u I) * halfHeightKernel z := by
    have hzc : z ∈ closedBall (0 : ℂ) 2 := ball_subset_closedBall
      (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hz)
    have hprod : ‖z.im‖ * u z ≤ A * u I := by
      by_cases hp : 0 < z.im
      · simpa only [Real.norm_eq_abs, abs_of_pos hp] using hheight u hu huc hn z ⟨hp, hz⟩
      · have hm : z.im < 0 := lt_of_le_of_ne (le_of_not_gt hp) hzne
        have hcz : conj z ∈ UpperHalfPlane.upperHalfPlaneSet ∩ ball (0 : ℂ) 1 := by
          refine ⟨?_, ?_⟩
          · change 0 < (conj z).im
            simpa using neg_pos.mpr hm
          · simpa only [mem_ball_zero_iff, norm_conj] using hz
        have h := hheight u hu huc hn (conj z) hcz
        simpa only [Real.norm_eq_abs, abs_of_neg hm, conj_im, hsym z hzc] using h
    have him : 0 < ‖z.im‖ := norm_pos_iff.mpr hzne
    have hdiv : u z ≤ (A * u I) / ‖z.im‖ := by
      apply (le_div_iff₀ him).mpr
      simpa only [mul_comm] using hprod
    have hsq : (Real.sqrt (A * u I) * halfHeightKernel z)^2 = (A * u I) / ‖z.im‖ := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hA0 hnI), halfHeightKernel_sq hzne, div_eq_mul_inv]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (halfHeightKernel_nonneg _))).mp
    rw [Real.sq_sqrt (hn z hzc), hsq]
    exact hdiv
  have hbound : (∫z in ball (0 : ℂ) 1, Real.sqrt (u z)) ≤ Real.sqrt (A * u I) * J := by
    rw [←integral_const_mul]
    apply integral_mono_ae hi (integrableOn_halfHeightKernel_unit_ball.const_mul _)
    filter_upwards [ae_restrict_of_ae Complex.ae_im_ne_zero,
      ae_restrict_mem measurableSet_ball] with z hzne hz
    exact hb z hz hzne
  have hrewrite : Real.sqrt (A * u I) * J = (Real.sqrt A * J) * Real.sqrt (u I) := by
    rw [Real.sqrt_mul hA0]
    ring
  rw [hrewrite] at hbound
  exact hbound.trans (by dsimp only [C]; nlinarith [Real.sqrt_nonneg (u I)])

#print axioms exists_uniform_symmetric_sqrt_moment_bound

end Cantor.InverseSpectral.DirectCauchy
