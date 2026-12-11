module

public import TauCeti.Analysis.Complex.Herglotz.Basic

/-! # Exact norm control from the genuine Herglotz representation

The literal circle kernel is bounded by (1+r)/(1-r) on the closed
subdisk of radius r<1. The actual canonical Herglotz representation,
whose positive measure has mass Re F(0), therefore gives this norm
bound for every holomorphic positive-real function normalized real at
zero. No representing measure or norm estimate is supplied as a premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Metric Set TauCeti MeasureTheory

theorem herglotz_circle_kernel_norm_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {w : ℂ} (hw : ‖w‖ ≤ r) (ζ : Circle) :
    ‖((ζ : ℂ)+w)/((ζ : ℂ)-w)‖ ≤ (1+r)/(1-r) := by
  have hnum : ‖(ζ : ℂ)+w‖ ≤ 1+r := by
    have h := norm_add_le (ζ : ℂ) w
    rw [Circle.norm_coe] at h
    linarith
  have hden : 1-r ≤ ‖(ζ : ℂ)-w‖ := by
    have h := norm_sub_norm_le (ζ : ℂ) w
    rw [Circle.norm_coe] at h
    linarith
  have hdpos : 0 < ‖(ζ : ℂ)-w‖ := (sub_pos.mpr hr1).trans_le hden
  rw [norm_div, div_le_div_iff₀ hdpos (sub_pos.mpr hr1)]
  exact (mul_le_mul_of_nonneg_right hnum (sub_nonneg.mpr hr1.le)).trans
    (mul_le_mul_of_nonneg_left hden (by positivity))

theorem herglotzTransform_norm_le_mass (μ : Measure Circle) [IsFiniteMeasure μ]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {w : ℂ} (hw : ‖w‖ ≤ r) :
    ‖μ.herglotzTransform w‖ ≤ ((1+r)/(1-r))*μ.real univ := by
  rw [Measure.herglotzTransform_def]
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall
    (fun ζ => herglotz_circle_kernel_norm_le hr0 hr1 hw ζ))

theorem positive_real_disk_norm_le_center {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1))
    (hre : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (F w).re) (him : (F 0).im = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {w : ℂ} (hw : ‖w‖ ≤ r) :
    ‖F w‖ ≤ ((1+r)/(1-r))*(F 0).re := by
  obtain ⟨μ, hμ, hrep⟩ := exists_isFiniteMeasure_eq_herglotzTransform_add hF hre
  letI : IsFiniteMeasure μ := hμ
  have hwball : w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right]
    exact hw.trans_lt hr1
  have hzero := hrep 0 (mem_ball_self one_pos)
  simp only [Measure.herglotzTransform_zero, him, ofReal_zero, zero_mul, add_zero] at hzero
  have hmass : μ.real univ = (F 0).re := by
    have h := congrArg Complex.re hzero
    simpa only [ofReal_re] using h.symm
  rw [hrep w hwball, him, ofReal_zero, zero_mul, add_zero, ← hmass]
  exact herglotzTransform_norm_le_mass μ hr0 hr1 hw

#print axioms herglotz_circle_kernel_norm_le
#print axioms herglotzTransform_norm_le_mass
#print axioms positive_real_disk_norm_le_center

end Cantor.InverseSpectral.InfiniteAbel
