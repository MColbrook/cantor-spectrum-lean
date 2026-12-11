module

public import Cantor.InverseSpectral.InfiniteAbel.HerglotzNormBound
public import Cantor.InverseSpectral.InfiniteAbel.NormalizedGreenLog
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-! # Actual compact norm control of normalized holomorphic Green logarithms

The genuine Cayley bijection transports minus the normalized Green
logarithm to a positive-real holomorphic disk function, real at zero.
Its actual Herglotz norm bound is controlled by G(p,i). A compact set
of upper-half-plane points has Cayley image in one strict subdisk,
so the resulting comparison constant is uniform over all real poles.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory UpperHalfPlane
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem negative_real_upper_norm_le {L : ℂ → ℂ} {G : ℂ → ℝ}
    (hL : AnalyticOnNhd ℂ L upperHalfPlaneSet)
    (hRe : ∀ z ∈ upperHalfPlaneSet, (L z).re = -G z)
    (hLI : L I = (-G I : ℝ)) (hG0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ G z)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hψ : ‖(z-I)/(z+I)‖ ≤ r) : ‖L z‖ ≤ ((1+r)/(1-r))*G I := by
  let F : ℂ → ℂ := fun w => -L (I*(1+w)/(1-w))
  have hF : DifferentiableOn ℂ F (ball 0 1) := by
    convert! hL.differentiableOn.comp_I_mul_one_add_div_one_sub.neg using 1
  have hF0 : F 0 = (G I : ℂ) := by
    dsimp only [F]
    simp only [add_zero, sub_zero, mul_one, div_one, hLI, ofReal_neg, neg_neg]
  have hFRe : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (F w).re := by
    intro w hw
    have hupper := bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw
    change 0 ≤ (-L (I*(1+w)/(1-w))).re
    rw [neg_re, hRe _ hupper, neg_neg]
    exact hG0 _ hupper
  have hFi : (F 0).im = 0 := by rw [hF0]; simp
  have hbound := positive_real_disk_norm_le_center hF hFRe hFi hr0 hr1 hψ
  have hzI : z+I ≠ 0 := by
    intro heq
    have him := congrArg Complex.im heq
    simp only [add_im, Complex.I_im, zero_im] at him
    have hzpos : 0 < z.im := hz
    linarith
  have hFinv : F ((z-I)/(z+I)) = -L z := by
    change -L (I*(1+(z-I)/(z+I))/(1-(z-I)/(z+I))) = -L z
    rw [I_mul_one_add_sub_I_div_add_I_div_one_sub hzI]
  rw [hFinv, norm_neg, hF0, ofReal_re] at hbound
  exact hbound

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
  (hden : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1))

theorem originalGreenLog_norm_le (p : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) (hψ : ‖(z-I)/(z+I)‖ ≤ r) :
    ‖originalGreenLog enum D labels ha hb hE hmin hU hk hden p z‖ ≤
      ((1+r)/(1-r))*originalDenjoyGreen D p I := by
  have hs := originalGreenLog_spec enum D labels ha hb hE hmin hU hk hden p
  exact negative_real_upper_norm_le hs.1 hs.2.1 hs.2.2
    (fun z _ => originalDenjoyGreen_nonneg enum D labels ha hb hE hmin hk hden p z) hr0 hr1 hz hψ

theorem exists_compact_originalGreenLog_bound {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ upperHalfPlaneSet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, ∀ z ∈ K,
      ‖originalGreenLog enum D labels ha hb hE hmin hU hk hden p z‖ ≤ C*originalDenjoyGreen D p I := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, by simp⟩
  have hzI : ∀ z ∈ K, z+I ≠ 0 := by
    intro z hz heq
    have him := congrArg Complex.im heq
    simp only [add_im, Complex.I_im, zero_im] at him
    have hzpos : 0 < z.im := hsub hz
    linarith
  have hψc : ContinuousOn (fun z : ℂ => (z-I)/(z+I)) K :=
    (continuous_id.sub continuous_const).continuousOn.div
      (continuous_id.add continuous_const).continuousOn hzI
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne hψc.norm
  let r : ℝ := ‖(z₀-I)/(z₀+I)‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := by
    have hw := bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo (hsub hz₀)
    simpa only [mem_ball, dist_zero_right] using hw
  refine ⟨(1+r)/(1-r), by positivity, fun p z hz => ?_⟩
  exact originalGreenLog_norm_le enum D labels ha hb hE hmin hU hk hden p hr0 hr1 (hsub hz) (hmax hz)

#print axioms negative_real_upper_norm_le
#print axioms originalGreenLog_norm_le
#print axioms exists_compact_originalGreenLog_bound

end Cantor.InverseSpectral.InfiniteAbel
