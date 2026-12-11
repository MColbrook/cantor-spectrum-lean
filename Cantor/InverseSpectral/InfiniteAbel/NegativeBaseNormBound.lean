module

public import Cantor.InverseSpectral.InfiniteAbel.NegativeBaseGreenLog
public import Cantor.InverseSpectral.InfiniteAbel.GreenLogNormBound

/-! # Compact norm control at the genuine negative physical basepoint

An actual compact set in the upper half-plane has Cayley image in a
strict subdisk. The Herglotz norm comparison therefore applies uniformly
to every normalized negative-real-part logarithm. Applying it to the
square pullback controls the physical Green logarithm by G(p,-1).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory UpperHalfPlane
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem exists_compact_negative_real_upper_bound {K : Set ℂ}
    (hK : IsCompact K) (hsub : K ⊆ upperHalfPlaneSet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℂ → ℂ) (G : ℂ → ℝ),
      AnalyticOnNhd ℂ L upperHalfPlaneSet →
      (∀ z ∈ upperHalfPlaneSet, (L z).re = -G z) → L I = (-G I : ℝ) →
      (∀ z ∈ upperHalfPlaneSet, 0 ≤ G z) → ∀ z ∈ K, ‖L z‖ ≤ C*G I := by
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
  refine ⟨(1+r)/(1-r), by positivity, fun L G hL hRe hLI hG z hz => ?_⟩
  exact negative_real_upper_norm_le hL hRe hLI hG hr0 hr1 (hsub hz) (hmax hz)

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
  (hden : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1))

theorem exists_compact_negativeBaseGreenLog_bound {K : Set ℂ}
    (hK : IsCompact K) (hsub : K ⊆ (realRay 0)ᶜ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ) (hp0 : 0 ≤ p), ∀ z ∈ K,
      ‖negativeBaseGreenLog enum D labels ha hb hE hmin hU hk hden p hp0 z‖ ≤
        C*originalDenjoyGreen D p (-1) := by
  have hc : ContinuousOn upperSlitRoot K := fun z hz =>
    (analyticAt_upperSlitRoot (hsub hz)).continuousAt.continuousWithinAt
  have hrootK : IsCompact (upperSlitRoot '' K) := hK.image_of_continuousOn hc
  have hrootsub : upperSlitRoot '' K ⊆ upperHalfPlaneSet := by
    rintro w ⟨z, hz, rfl⟩
    exact upperSlitRoot_mem_upper (hsub hz)
  obtain ⟨C, hC, hbound⟩ := exists_compact_negative_real_upper_bound hrootK hrootsub
  refine ⟨C, hC, fun p hp0 z hz => ?_⟩
  have hs := squareGreenLog_spec enum D labels ha hb hE hmin hU hk hden p hp0
  have hLI : squareGreenLog enum D labels ha hb hE hmin hU hk hden p hp0 I =
      (-originalDenjoyGreen D p (I^2) : ℝ) := by simpa only [Complex.I_sq] using hs.2.2
  have hbnd := hbound _ (fun w => originalDenjoyGreen D p (w^2)) hs.1 hs.2.1 hLI
    (fun w _ => originalDenjoyGreen_nonneg enum D labels ha hb hE hmin hk hden p (w^2))
    (upperSlitRoot z) (mem_image_of_mem _ hz)
  simpa only [negativeBaseGreenLog, Complex.I_sq] using hbnd

#print axioms exists_compact_negative_real_upper_bound
#print axioms exists_compact_negativeBaseGreenLog_bound

end Cantor.InverseSpectral.InfiniteAbel
