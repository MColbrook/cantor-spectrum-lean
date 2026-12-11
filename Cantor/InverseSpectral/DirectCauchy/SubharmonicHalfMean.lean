module

public import Cantor.InverseSpectral.DirectCauchy.SubharmonicMean
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # A genuine local half-power mean estimate

The weighted maximum of u(z)(1-|z|)^4 and the proved full-radius mean
inequality yield the small-power bound. No claim that sqrt(u) is
subharmonic is used.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set MeasureTheory TauCeti InnerProductSpace
open scoped Topology ENNReal

theorem sqrt_value_le_integral_sqrt_of_subharmonic {u : ℂ → ℝ}
    (hu : SubharmonicOn u (ball 0 1)) (huc : ContinuousOn u (closedBall 0 1))
    (hn : ∀z ∈ closedBall (0 : ℂ) 1, 0 ≤ u z) :
    Real.sqrt (u 0) ≤ (16 / Real.pi) * ∫z in ball (0 : ℂ) 1, Real.sqrt (u z) := by
  let J : ℝ := ∫z in ball (0 : ℂ) 1, Real.sqrt (u z)
  have hJ : 0 ≤ J := integral_nonneg (fun _ => Real.sqrt_nonneg _)
  have hsi : IntegrableOn (fun z => Real.sqrt (u z)) (ball (0 : ℂ) 1) :=
    ((Real.continuous_sqrt.comp_continuousOn huc).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  by_cases hu0 : u 0 ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos hu0]
    exact mul_nonneg (by positivity) hJ
  have hu0p : 0 < u 0 := lt_of_not_ge hu0
  let W : ℂ → ℝ := fun z => u z * (1 - ‖z‖)^4
  have hWc : ContinuousOn W (closedBall 0 1) := huc.mul
    ((continuous_const.sub continuous_norm).pow 4).continuousOn
  obtain ⟨w, hw, hwmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self (by norm_num)⟩ hWc
  let d : ℝ := 1 - ‖w‖
  have hd0 : 0 ≤ d := by
    dsimp only [d]
    exact sub_nonneg.mpr (mem_closedBall_zero_iff.mp hw)
  have hmax0 : u 0 ≤ u w * d^4 := by
    have h := hwmax (mem_closedBall_self (by norm_num))
    change W 0 ≤ W w at h
    simpa only [W, norm_zero, sub_zero, one_pow, mul_one, d] using
      h
  have hprod : 0 < u w * d^4 := hu0p.trans_le hmax0
  have huw : 0 < u w := by
    by_contra h
    have hnon := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (pow_nonneg hd0 4)
    exact hprod.not_ge hnon
  have hd : 0 < d := by
    by_contra h
    have heq : d = 0 := le_antisymm (le_of_not_gt h) hd0
    simpa only [heq, zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero, lt_self_iff_false] using hprod
  have hball : closedBall w (d/2) ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    have hdist : ‖z - w‖ ≤ d/2 := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hzle : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z-w) w
    rw [mem_ball_zero_iff]
    dsimp only [d] at hd ⊢
    dsimp only [d] at hdist
    linarith
  have hpoint (z : ℂ) (hz : z ∈ ball w (d/2)) : u z ≤ 16 * u w := by
    have hzw : ‖z - w‖ < d/2 := by simpa only [mem_ball, dist_eq_norm] using hz
    have hzle : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z-w) w
    have hgap : d/2 ≤ 1 - ‖z‖ := by dsimp only [d] at *; linarith
    have hpow : (d/2)^4 ≤ (1 - ‖z‖)^4 :=
      pow_le_pow_left₀ (by positivity) hgap 4
    have huz : 0 ≤ u z := hn z (ball_subset_closedBall (hball (ball_subset_closedBall hz)))
    have hweight := hwmax (ball_subset_closedBall (hball (ball_subset_closedBall hz)))
    change u z * (1 - ‖z‖)^4 ≤ u w * d^4 at hweight
    have hscaled := (mul_le_mul_of_nonneg_left hpow huz).trans hweight
    have hd4 : 0 < d^4 := pow_pos hd _
    have hrewrite : u z * d^4 ≤ (16 * u w) * d^4 := by
      nlinarith [hscaled]
    exact le_of_mul_le_mul_right hrewrite hd4
  have hsqrt (z : ℂ) (hz : z ∈ ball w (d/2)) :
      Real.sqrt (u z) ≤ 4 * Real.sqrt (u w) := by
    have h := Real.sqrt_le_sqrt (hpoint z hz)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)] at h
    have h16 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa only [h16] using h
  have hsub : ball w (d/2) ⊆ ball (0 : ℂ) 1 := ball_subset_closedBall.trans hball
  have hui : IntegrableOn u (ball (0 : ℂ) 1) :=
    (huc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hbound : (∫z in ball w (d/2), u z) ≤
      4 * Real.sqrt (u w) * J := by
    calc
      _ ≤ ∫z in ball w (d/2), (4 * Real.sqrt (u w)) * Real.sqrt (u z) := by
        apply setIntegral_mono_on (hui.mono_set hsub)
          ((hsi.mono_set hsub).const_mul _) measurableSet_ball
        intro z hz
        have hsq := Real.sq_sqrt (hn z (ball_subset_closedBall (hsub hz)))
        nlinarith [mul_le_mul_of_nonneg_right (hsqrt z hz) (Real.sqrt_nonneg (u z))]
      _ = (4 * Real.sqrt (u w)) * ∫z in ball w (d/2), Real.sqrt (u z) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hsi (ae_of_all _ (fun _ => Real.sqrt_nonneg _)) hsub.eventuallySubset)
        (by positivity)
  have hmean := subharmonic_mul_le_ball_integral (mu := volume)
    (hu.mono (ball_subset_closedBall.trans hball)) (huc.mono (hball.trans ball_subset_closedBall))
  have hvol : volume.real (ball w (d/2)) = (d/2)^2 * Real.pi := by
    simp only [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ d/2), ENNReal.coe_toReal, NNReal.coe_real_pi]
  rw [hvol] at hmean
  have hrootw : 0 < Real.sqrt (u w) := Real.sqrt_pos.mpr huw
  have hrootwsq : (Real.sqrt (u w))^2 = u w := Real.sq_sqrt huw.le
  have hroot0 : Real.sqrt (u 0) ≤ Real.sqrt (u w) * d^2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hu0p.le, mul_pow, hrootwsq, ←pow_mul]
    norm_num at hmax0 ⊢
    exact hmax0
  have hprodle : (Real.pi * d^2 * Real.sqrt (u w)) * Real.sqrt (u w) ≤
      (16 * J) * Real.sqrt (u w) := by
    calc
      _ = 4 * ((d/2)^2 * Real.pi * u w) := by
        conv_rhs => rw [←hrootwsq]
        ring
      _ ≤ 4 * (4 * Real.sqrt (u w) * J) :=
        mul_le_mul_of_nonneg_left (hmean.trans hbound) (by norm_num)
      _ = _ := by ring
  have hlinear := le_of_mul_le_mul_right hprodle hrootw
  apply hroot0.trans
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ Real.pi_pos).mpr
  nlinarith [hlinear]

#print axioms sqrt_value_le_integral_sqrt_of_subharmonic

end Cantor.InverseSpectral.DirectCauchy
