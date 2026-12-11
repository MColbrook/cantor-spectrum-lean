module

public import TauCeti.Analysis.Complex.Wirtinger.Green
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-! # The actual complex Green differential and the disc Laplacian

This is the canonical Wirtinger Stokes theorem, applied to the genuine
complex derivative of a smooth real potential. It fixes the sign and the
factor of two used in subsequent Green-character calculations.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open scoped Topology ContDiff Laplacian

def complexGreenDifferential (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  -2*wirtingerDeriv (fun w => (u w : ℂ)) z 1

theorem conjWirtingerDeriv_wirtingerDeriv_laplacian {g : ℂ → ℂ} {z : ℂ}
    (hg : ContDiffAt ℝ 2 g z) :
    conjWirtingerDeriv (fun w => wirtingerDeriv g w 1) z 1 = (4 : ℂ)⁻¹*Δ g z := by
  rw [conjWirtingerDeriv_wirtingerDeriv_self hg 1,
    laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [smul_eq_mul,mul_one]

theorem circleIntegral_wirtingerDeriv_eq_laplacian {g : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hg : ∀ z ∈ closedBall c r, ContDiffAt ℝ 2 g z) :
    ∮ z in C(c,r), wirtingerDeriv g z 1 = (I/2)*(∫ z in ball c r, Δ g z) := by
  have h := integral_ball_conjWirtingerDeriv_eq_circleIntegral hr
    (fun z hz => (hg z hz).wirtingerDeriv_apply (m := 1) (by norm_num) 1)
  have hEq : (∫ z in ball c r, conjWirtingerDeriv (fun w => wirtingerDeriv g w 1) z 1) =
      (4 : ℂ)⁻¹*(∫ z in ball c r, Δ g z) := by
    calc
      _ = ∫ z in ball c r, (4 : ℂ)⁻¹*Δ g z :=
        setIntegral_congr_fun measurableSet_ball (fun z hz =>
          conjWirtingerDeriv_wirtingerDeriv_laplacian (hg z (ball_subset_closedBall hz)))
      _ = _ := integral_const_mul _ _
  rw [hEq] at h
  simp only [smul_eq_mul] at h
  calc
    _ = (2*I)*((4 : ℂ)⁻¹*(∫ z in ball c r, Δ g z)) := by
      rw [h,mul_inv_cancel_left₀ (mul_ne_zero two_ne_zero I_ne_zero)]
    _ = _ := by ring

theorem circleIntegral_complexGreenDifferential {u : ℂ → ℝ} {c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hu : ∀ z ∈ closedBall c r, ContDiffAt ℝ 2 u z) :
    ∮ z in C(c,r), complexGreenDifferential u z = -I*(∫ z in ball c r, (Δ u z : ℂ)) := by
  have hc : ∀ z ∈ closedBall c r, ContDiffAt ℝ 2 (fun w => (u w : ℂ)) z :=
    fun z hz => Complex.ofRealCLM.contDiff.contDiffAt.comp z (hu z hz)
  have hlap : ∀ z ∈ closedBall c r, Δ (fun w => (u w : ℂ)) z = (Δ u z : ℂ) := by
    intro z hz
    exact (hu z hz).laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  simp only [complexGreenDifferential,circleIntegral.integral_const_mul]
  rw [circleIntegral_wirtingerDeriv_eq_laplacian hr hc]
  rw [setIntegral_congr_fun measurableSet_ball (fun z hz => hlap z (ball_subset_closedBall hz))]
  ring

#print axioms conjWirtingerDeriv_wirtingerDeriv_laplacian
#print axioms circleIntegral_wirtingerDeriv_eq_laplacian
#print axioms circleIntegral_complexGreenDifferential

end Cantor.InverseSpectral.InfiniteAbel
