module

public import Cantor.InverseSpectral.DirectCauchy.SharpBallHarnack
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation

/-! # Actual inverse-height comparison in a tangent disk

A positive harmonic function in the upper half of the radius-two disk
is normalized on a genuine radius-one-half disk tangent to the real
axis. The sharp planar kernel comparison gives the inverse-height
bound, including arbitrarily small positive heights. No boundary
Harnack estimate is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set TauCeti InnerProductSpace
open scoped Topology

theorem tangent_disk_vertical_harnack {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u (UpperHalfPlane.upperHalfPlaneSet ∩ ball 0 2))
    (huc : ContinuousOn u (closedBall 0 2))
    (hn : ∀z ∈ closedBall (0 : ℂ) 2, 0 ≤ u z)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : 0 < y) (hyh : y ≤ 1/2) :
    u ((x : ℂ) + (y : ℂ)*I) ≤ u ((x : ℂ) + (1/2 : ℂ)*I) / y := by
  let c : ℂ := (x : ℂ) + (1/2 : ℂ)*I
  let T : ℂ → ℂ := fun w => c + (1/2 : ℝ) • w
  let f : ℂ → ℝ := u ∘ T
  have hc : ‖c‖ ≤ 3/2 := by
    calc
      _ ≤ ‖(x : ℂ)‖ + ‖(1/2 : ℂ)*I‖ := norm_add_le _ _
      _ = |x| + 1/2 := by simp only [norm_mul, norm_I, mul_one, norm_div,
          norm_one, norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by linarith
  have hmap (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1) : T w ∈ closedBall (0 : ℂ) 2 := by
    rw [mem_closedBall_zero_iff]
    have hw' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
    calc
      _ ≤ ‖c‖ + ‖(1/2 : ℝ) • w‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_smul]; norm_num; linarith
  have hmapOpen (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
      T w ∈ UpperHalfPlane.upperHalfPlaneSet ∩ ball (0 : ℂ) 2 := by
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    constructor
    · change 0 < (c + (1/2 : ℝ) • w).im
      have him : -1 < w.im := by linarith [(abs_le.mp (abs_im_le_norm w)).1]
      simp only [c, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.div_im, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.div_re, Complex.one_re, zero_mul, one_mul,
        mul_zero, zero_add, add_zero, Complex.smul_im]
      norm_num
      linarith
    · rw [mem_ball_zero_iff]
      calc
        _ ≤ ‖c‖ + ‖(1/2 : ℝ) • w‖ := norm_add_le _ _
        _ < 2 := by rw [norm_smul]; norm_num; linarith
  have hTc : Continuous T := by fun_prop
  have hfc : ContinuousOn f (closedBall 0 1) := huc.comp hTc.continuousOn hmap
  have hfn : ∀w ∈ closedBall (0 : ℂ) 1, 0 ≤ f w := fun w hw => hn _ (hmap w hw)
  have hfh : HarmonicOnNhd f (ball 0 1) := by
    intro w hw
    exact (harmonicAt_comp_const_add_smul_iff c (by norm_num : (1/2 : ℝ) ≠ 0)).mpr
      (hu _ (hmapOpen w hw))
  let w : ℂ := ((2*y-1 : ℝ) : ℂ)*I
  have hwn : ‖w‖ = 1 - 2*y := by
    simp only [w, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonpos (by linarith)]
    ring
  have hw : ‖w‖ < 1 := by rw [hwn]; linarith
  have hTw : T w = (x : ℂ) + (y : ℂ)*I := by
    dsimp only [T, c, w]
    simp only [Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  have hratio : (1 + ‖w‖) / (1 - ‖w‖) ≤ 1/y := by
    rw [hwn]
    apply (div_le_div_iff₀ (by linarith : 0 < 1-(1-2*y)) hy).mpr
    nlinarith
  have h := sharp_harnack_complex_unit_ball hfh hfc hfn hw
  calc
    _ = f w := by simp only [f, Function.comp_apply, hTw]
    _ ≤ (1 + ‖w‖) / (1 - ‖w‖) * f 0 := h
    _ ≤ (1/y) * f 0 := mul_le_mul_of_nonneg_right hratio (hfn 0 (by simp))
    _ = _ := by simp only [f, Function.comp_apply, T, smul_zero, add_zero, c]; ring

#print axioms tangent_disk_vertical_harnack

end Cantor.InverseSpectral.DirectCauchy
