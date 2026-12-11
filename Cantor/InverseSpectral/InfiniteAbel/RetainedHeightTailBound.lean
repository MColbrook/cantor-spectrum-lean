module

public import Cantor.InverseSpectral.InfiniteAbel.ExtendedFiniteCoordinates
public import Cantor.InverseSpectral.InfiniteAbel.FiniteHeightCoordinateBound
public import Cantor.InverseSpectral.InfiniteAbel.GapCharacterIdentity

/-! # Actual common Abel-tail bounds from exact retained comb heights

Each retained gap term is controlled by its actual slit height. Missing
gaps have collapsed endpoints and zero terms. Consequently a common
vertical Martin comparison and exact retained heights give a literal
summable BCF majorant, without density bounds for the moving finite sets.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization
open scoped Topology BigOperators BoundedContinuousFunction

theorem norm_extendedFinite_offDiagonalTerm_le_retained_height
    {N : ℕ → ℕ} (D : ∀ n, FiniteGapData (N n)) (labels : ∀ n, Fin (N n) ≃ Fin (N n))
    (height : ℕ → ℝ) (hh : ∀ j, 0 ≤ height j)
    (hheight : ∀ n (j : Fin (N n)), (D n).finiteSlitHeight (labels n j) = height j.val)
    (n k : ℕ) (hk : k < N n) {c C : ℝ}
    (hc : c ∈ Ioo ((D n).left (labels n ⟨k, hk⟩)) ((D n).right (labels n ⟨k, hk⟩)))
    (hC : 0 ≤ C) (hline : ∀ z : ℂ, z.re = c → 1 ≤ C * (D n).finiteMartin z) (j : ℕ) :
    ‖offDiagonalTerm (extendedFiniteLeft D labels n) (extendedFiniteRight D labels n)
      (extendedFiniteCoordinate D labels n) (continuous_extendedFiniteCoordinate D labels n)
      (extendedFiniteCoordinate_offDiagonal D labels n) k j‖ ≤ C * height j := by
  classical
  by_cases hj : j < N n
  · apply norm_offDiagonalTerm_le _ _ (extendedFiniteLeft_le_right D labels n) _ _ _ k
      (fun l => C * height l) (fun l => mul_nonneg hC (hh l))
    intro l hl x hx
    by_cases hln : l < N n
    · have hne : labels n ⟨l, hln⟩ ≠ labels n ⟨k, hk⟩ :=
        fun h => hl (congrArg Fin.val ((labels n).injective h))
      simp only [extendedFiniteLeft, extendedFiniteRight, dif_pos hln] at hx
      simp only [extendedFiniteCoordinate, extendedFiniteLeft, dif_pos hk, dif_pos hln]
      have h := (D n).normalizedHarmonicCoordinate_deviation_le_height
        (labels n ⟨k, hk⟩) (labels n ⟨l, hln⟩) hne hc hC hline hx
      simpa only [hheight] using h
    · simp only [extendedFiniteLeft, extendedFiniteRight, dif_neg hln] at hx ⊢
      have hx0 : x = 0 := le_antisymm hx.2 hx.1
      rw [hx0, sub_self, abs_zero]
      exact mul_nonneg hC (hh l)
  · rw [extendedFinite_offDiagonalTerm_eq_zero D labels n k j (le_of_not_gt hj), norm_zero]
    exact mul_nonneg hC (hh j)

theorem eventually_extendedFinite_abel_tail_bound
    {N : ℕ → ℕ} (D : ∀ n, FiniteGapData (N n)) (labels : ∀ n, Fin (N n) ≃ Fin (N n))
    (height : ℕ → ℝ) (hs : Summable height) (hh : ∀ j, 0 ≤ height j)
    (hheight : ∀ n (j : Fin (N n)), (D n).finiteSlitHeight (labels n j) = height j.val)
    (k : ℕ) {c C : ℝ} (hC : 0 ≤ C)
    (hlate : ∀ᶠ n in atTop, ∃ hk : k < N n,
      c ∈ Ioo ((D n).left (labels n ⟨k, hk⟩)) ((D n).right (labels n ⟨k, hk⟩)))
    (hline : ∀ᶠ n in atTop, ∀ z : ℂ, z.re = c → 1 ≤ C * (D n).finiteMartin z) :
    Summable (fun j => C * height j) ∧ ∀ᶠ n in atTop, ∀ j,
      ‖offDiagonalTerm (extendedFiniteLeft D labels n) (extendedFiniteRight D labels n)
        (extendedFiniteCoordinate D labels n) (continuous_extendedFiniteCoordinate D labels n)
        (extendedFiniteCoordinate_offDiagonal D labels n) k j‖ ≤ C * height j := by
  refine ⟨hs.mul_left C, ?_⟩
  filter_upwards [hlate, hline] with n hn hn' j
  obtain ⟨hk, hc⟩ := hn
  exact norm_extendedFinite_offDiagonalTerm_le_retained_height D labels height hh hheight n k hk hc hC hn' j

#print axioms norm_extendedFinite_offDiagonalTerm_le_retained_height
#print axioms eventually_extendedFinite_abel_tail_bound

end Cantor.InverseSpectral.InfiniteAbel
