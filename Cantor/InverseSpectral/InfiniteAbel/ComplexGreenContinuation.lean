module

public import Cantor.InverseSpectral.InfiniteAbel.ComplexGreenFactor
public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenRegularPart
public import Cantor.InverseSpectral.InfiniteAbel.AnalyticEqualModulus

/-! # Constructed local continuation and actual simple zeros of Green factors

The original Green function is harmonic through every real gap away
from its pole, and its actual regular part is harmonic at the pole.
Canonical local harmonic conjugation gives literal holomorphic models.
Exact phase uniqueness glues them to any upper-half-plane factor of
modulus exp(-G). At the pole the extension is (z-p) times a holomorphic
nowhere-zero function, so the zero has precisely order one.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric Set TauCeti UpperHalfPlane
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open MeasureTheory
open scoped Topology ENNReal

theorem upper_half_ball_nonempty (c : ℝ) {r : ℝ} (hr : 0 < r) :
    (ball (c : ℂ) r ∩ upperHalfPlaneSet).Nonempty := by
  refine ⟨(c : ℂ)+(r/2 : ℝ)*I, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    have heq : ((c : ℂ)+(r/2 : ℝ)*I)-(c : ℂ) = (r/2 : ℝ)*I := by ring
    rw [heq, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  · change 0 < (((c : ℂ)+(r/2 : ℝ)*I).im)
    simpa using half_pos hr

theorem analytic_unit_multiple_extension {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hconn : IsPreconnected (U ∩ V)) (hne : (U ∩ V).Nonempty) {B F : ℂ → ℂ}
    (hB : AnalyticOnNhd ℂ B V) (hF : AnalyticOnNhd ℂ F U)
    (hF0 : ∀ z ∈ U ∩ V, F z ≠ 0) (hnorm : ∀ z ∈ U ∩ V, ‖B z‖ = ‖F z‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ AnalyticOnNhd ℂ (fun z => c*F z) U ∧
      EqOn (fun z => c*F z) B (U ∩ V) := by
  obtain ⟨c, hc, heq⟩ := analytic_equal_modulus_eq_unit_mul (hU.inter hV) hconn hne
    (hB.mono inter_subset_right) (hF.mono inter_subset_left) hF0 hnorm
  exact ⟨c, hc, analyticOnNhd_const.mul hF, fun z hz => (heq z hz).symm⟩

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
  (hden : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1))

include ha hb hE hmin hU hk hden

theorem original_complexGreenFactor_local_nonzero_extension {p c : ℝ}
    (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) (hc : (c : ℂ) ∈ (realCarrier E)ᶜ) (hcp : c ≠ p)
    {B : ℂ → ℂ} (hB : AnalyticOnNhd ℂ B upperHalfPlaneSet)
    (hBnorm : ∀ z ∈ upperHalfPlaneSet, ‖B z‖ = Real.exp (-originalDenjoyGreen D p z)) :
    ∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball (c : ℂ) r) ∧
      EqOn F B (ball (c : ℂ) r ∩ upperHalfPlaneSet) ∧
      (∀ z ∈ ball (c : ℂ) r, F z ≠ 0) ∧
      (∀ z ∈ ball (c : ℂ) r, ‖F z‖ = Real.exp (-originalDenjoyGreen D p z)) := by
  have hclosed : IsClosed (realCarrier E) :=
    (isClosed_eq Complex.continuous_im continuous_const).inter (hE.preimage Complex.continuous_re)
  have hΩ : IsOpen ((realCarrier E)ᶜ \ {(p : ℂ)}) := hclosed.isOpen_compl.sdiff isClosed_singleton
  have hcΩ : (c : ℂ) ∈ (realCarrier E)ᶜ \ {(p : ℂ)} := ⟨hc, by simpa using hcp⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ _ hcΩ
  have hG := (harmonicOnNhd_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hden hp).mono hball
  obtain ⟨H, hH, hHre⟩ := hG.neg.exists_analyticOnNhd_re_eq_of_isSimplyConnected isOpen_ball
    (Convex.isSimplyConnected (convex_ball (c : ℂ) r) ⟨(c : ℂ), mem_ball_self hr⟩)
  let F₀ : ℂ → ℂ := fun z => Complex.exp (H z)
  have hF : AnalyticOnNhd ℂ F₀ (ball (c : ℂ) r) := hH.cexp
  have hF0 : ∀ z : ℂ, F₀ z ≠ 0 := fun _ => Complex.exp_ne_zero _
  have hFnorm : ∀ z ∈ ball (c : ℂ) r, ‖F₀ z‖ = Real.exp (-originalDenjoyGreen D p z) := by
    intro z hz
    have hre : (H z).re = -originalDenjoyGreen D p z := hHre hz
    change ‖Complex.exp (H z)‖ = _
    rw [Complex.norm_exp, hre]
  obtain ⟨a, ha1, haF, heq⟩ := analytic_unit_multiple_extension isOpen_ball isOpen_upperHalfPlaneSet
    (((convex_ball (c : ℂ) r).inter (convex_halfSpace_im_gt 0)).isPreconnected)
    (upper_half_ball_nonempty c hr) hB hF (fun z _ => hF0 z)
    (fun z hz => (hBnorm z hz.2).trans (hFnorm z hz.1).symm)
  refine ⟨r, hr, fun z => a*F₀ z, haF, heq, ?_, ?_⟩
  · intro z _
    exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [ha1]; norm_num)) (hF0 z)
  · intro z hz
    rw [norm_mul, ha1, one_mul, hFnorm z hz]

theorem original_complexGreenFactor_local_simple_zero {p : ℝ}
    (hp : (p : ℂ) ∈ (realCarrier E)ᶜ)
    {B : ℂ → ℂ} (hB : AnalyticOnNhd ℂ B upperHalfPlaneSet)
    (hBnorm : ∀ z ∈ upperHalfPlaneSet, ‖B z‖ = Real.exp (-originalDenjoyGreen D p z)) :
    ∃ r : ℝ, 0 < r ∧ ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q (ball (p : ℂ) r) ∧
      (∀ z ∈ ball (p : ℂ) r, Q z ≠ 0) ∧
      EqOn (fun z => (z-(p : ℂ))*Q z) B (ball (p : ℂ) r ∩ upperHalfPlaneSet) := by
  have hclosed : IsClosed (realCarrier E) :=
    (isClosed_eq Complex.continuous_im continuous_const).inter (hE.preimage Complex.continuous_re)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl _ hp
  have hreg := (harmonicOnNhd_originalGreenRegularPart enum D labels ha hb hE hmin hU hk hden hp).mono hball
  obtain ⟨H, hH, hHre⟩ := hreg.neg.exists_analyticOnNhd_re_eq_of_isSimplyConnected isOpen_ball
    (Convex.isSimplyConnected (convex_ball (p : ℂ) r) ⟨(p : ℂ), mem_ball_self hr⟩)
  let q : ℂ → ℂ := fun z => Complex.exp (H z)
  let F₀ : ℂ → ℂ := fun z => (z-(p : ℂ))*q z
  have hq : AnalyticOnNhd ℂ q (ball (p : ℂ) r) := hH.cexp
  have hF : AnalyticOnNhd ℂ F₀ (ball (p : ℂ) r) := (analyticOnNhd_id.sub analyticOnNhd_const).mul hq
  have hzp {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : z ≠ (p : ℂ) := by
    intro heq
    have him := congrArg Complex.im heq
    simp only [ofReal_im] at him
    exact (ne_of_gt hz) him
  have hF0 : ∀ z ∈ ball (p : ℂ) r ∩ upperHalfPlaneSet, F₀ z ≠ 0 := by
    intro z hz
    exact mul_ne_zero (sub_ne_zero.mpr (hzp hz.2)) (Complex.exp_ne_zero _)
  have hFnorm : ∀ z ∈ ball (p : ℂ) r ∩ upperHalfPlaneSet,
      ‖F₀ z‖ = Real.exp (-originalDenjoyGreen D p z) := by
    intro z hz
    have hn : 0 < ‖z-(p : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hzp hz.2))
    have hre : (H z).re = -originalGreenRegularPart D p z := hHre hz.1
    change ‖(z-(p : ℂ))*Complex.exp (H z)‖ = _
    rw [norm_mul, Complex.norm_exp, hre, originalGreenRegularPart_of_ne D p (hzp hz.2)]
    calc
      _ = Real.exp (Real.log ‖z-(p : ℂ)‖)*
          Real.exp (-(originalDenjoyGreen D p z+Real.log ‖z-(p : ℂ)‖)) := by rw [Real.exp_log hn]
      _ = Real.exp (Real.log ‖z-(p : ℂ)‖ +
          -(originalDenjoyGreen D p z+Real.log ‖z-(p : ℂ)‖)) := (Real.exp_add _ _).symm
      _ = _ := by congr 1; ring
  obtain ⟨a, ha1, _, heq⟩ := analytic_unit_multiple_extension isOpen_ball isOpen_upperHalfPlaneSet
    (((convex_ball (p : ℂ) r).inter (convex_halfSpace_im_gt 0)).isPreconnected)
    (upper_half_ball_nonempty p hr) hB hF hF0
    (fun z hz => (hBnorm z hz.2).trans (hFnorm z hz).symm)
  refine ⟨r, hr, fun z => a*q z, analyticOnNhd_const.mul hq, ?_, ?_⟩
  · intro z _
    exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [ha1]; norm_num)) (Complex.exp_ne_zero _)
  · intro z hz
    simpa only [F₀, mul_left_comm] using heq hz

#print axioms upper_half_ball_nonempty
#print axioms analytic_unit_multiple_extension
#print axioms original_complexGreenFactor_local_nonzero_extension
#print axioms original_complexGreenFactor_local_simple_zero

end Cantor.InverseSpectral.InfiniteAbel
