module

public import Cantor.InverseSpectral.InfiniteAbel.GapCoordinateDeviation
public import Cantor.InverseSpectral.InfiniteAbel.GapCircleContribution

/-! # Genuine continuous Abel coordinate series on the product divisor torus

The diagonal contribution uses the character circle, since its winding
is one. Every off-diagonal contribution has a literal continuous real
two-sheet lift. A proved summable uniform majorant makes their sum an
actual bounded continuous function, with an explicit uniform tail bound.
The construction and these generic convergence lemmas assume no inverse
or injectivity property of the resulting character map.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Set Cantor.MainAssembly
open scoped Topology BigOperators BoundedContinuousFunction

theorem coordinate_offDiagonal_endpoints {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
    {omega : ℂ → ℝ} {k j : ℕ} (hj : j ≠ k)
    (htrace : ∀ z ∈ Realization.Boundary.realCarrier E,
      omega z = if (enum k).right ≤ z.re then 1 else 0) :
    omega ((enum j).right : ℂ) = omega ((enum j).left : ℂ) := by
  rw [htrace _ ⟨by simp, (enum j).right_mem⟩, htrace _ ⟨by simp, (enum j).left_mem⟩]
  simp only [ofReal_re]
  rcases distinct_complementary_gaps_order (enum k) (enum j)
      (fun h => hj (enum.injective h).symm) with hkj | hjk
  · rw [ite_eq_left hkj, ite_eq_left (hkj.trans (enum j).left_lt_right.le)]
  · have hl : ¬(enum k).right ≤ (enum j).left := by
      linarith [(enum k).left_lt_right, (enum j).left_lt_right]
    have hr : ¬(enum k).right ≤ (enum j).right := by linarith [(enum k).left_lt_right]
    rw [ite_eq_right hl, ite_eq_right hr]

theorem coordinate_diagonal_jump {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
    {omega : ℂ → ℝ} (k : ℕ)
    (htrace : ∀ z ∈ Realization.Boundary.realCarrier E,
      omega z = if (enum k).right ≤ z.re then 1 else 0) :
    omega ((enum k).right : ℂ) - omega ((enum k).left : ℂ) = 1 := by
  rw [htrace _ ⟨by simp, (enum k).right_mem⟩, htrace _ ⟨by simp, (enum k).left_mem⟩]
  simp only [ofReal_re, le_refl, ite_true, ite_eq_right (not_le.mpr (enum k).left_lt_right),
    sub_zero]

def offDiagonalGapFunction (a : ℕ → ℝ) (omega : ℕ → ℂ → ℝ) (k j : ℕ) (x : ℝ) : ℝ :=
  if j = k then 0 else (omega k (x : ℂ) - omega k (a j : ℂ)) / 2

theorem continuous_offDiagonalGapFunction (a : ℕ → ℝ) (omega : ℕ → ℂ → ℝ)
    (hc : ∀ k, Continuous (omega k)) (k j : ℕ) :
    Continuous (offDiagonalGapFunction a omega k j) := by
  classical
  change Continuous (fun x : ℝ => if j = k then 0 else
    (omega k (x : ℂ) - omega k (a j : ℂ)) / 2)
  by_cases hj : j = k
  · simp only [ite_eq_left hj]
    exact continuous_const
  · simp only [ite_eq_right hj]
    exact (((hc k).comp continuous_ofReal).sub continuous_const).div_const 2

theorem offDiagonalGapFunction_left (a : ℕ → ℝ) (omega : ℕ → ℂ → ℝ) (k j : ℕ) :
    offDiagonalGapFunction a omega k j (a j) = 0 := by
  simp [offDiagonalGapFunction]

theorem offDiagonalGapFunction_right (a b : ℕ → ℝ) (omega : ℕ → ℂ → ℝ)
    (he : ∀ k j, j ≠ k → omega k (b j : ℂ) = omega k (a j : ℂ)) (k j : ℕ) :
    offDiagonalGapFunction a omega k j (b j) = 0 := by
  classical
  by_cases hj : j = k <;> simp only [offDiagonalGapFunction, hj, ite_true, ite_false]
  rw [he k j hj, sub_self, zero_div]

def offDiagonalTerm (a b : ℕ → ℝ) (omega : ℕ → ℂ → ℝ)
    (hc : ∀ k, Continuous (omega k))
    (he : ∀ k j, j ≠ k → omega k (b j : ℂ) = omega k (a j : ℂ))
    (k j : ℕ) : Divisors ℕ →ᵇ ℝ :=
  signedGapTerm a b (offDiagonalGapFunction a omega k)
    (continuous_offDiagonalGapFunction a omega hc k)
    (offDiagonalGapFunction_left a omega k)
    (offDiagonalGapFunction_right a b omega he k) j

theorem norm_offDiagonalTerm_le (a b : ℕ → ℝ) (hab : ∀ j, a j ≤ b j)
    (omega : ℕ → ℂ → ℝ) (hc : ∀ k, Continuous (omega k))
    (he : ∀ k j, j ≠ k → omega k (b j : ℂ) = omega k (a j : ℂ))
    (k : ℕ) (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hbound : ∀ j, j ≠ k → ∀ x ∈ Icc (a j) (b j),
      |omega k (x : ℂ) - omega k (a j : ℂ)| ≤ B j) (j : ℕ) :
    ‖offDiagonalTerm a b omega hc he k j‖ ≤ B j := by
  apply norm_signedGapTerm_le a b (offDiagonalGapFunction a omega k)
    (continuous_offDiagonalGapFunction a omega hc k)
    (offDiagonalGapFunction_left a omega k)
    (offDiagonalGapFunction_right a b omega he k) hab B
  intro l x hx
  by_cases hl : l = k
  · simpa only [offDiagonalGapFunction, ite_eq_left hl, abs_zero] using hB l
  · simp only [offDiagonalGapFunction, ite_eq_right hl, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := hbound l hl x hx
    linarith [hB l]

def offDiagonalSeries (a b : ℕ → ℝ) (omega : ℕ → ℂ → ℝ)
    (hc : ∀ k, Continuous (omega k))
    (he : ∀ k j, j ≠ k → omega k (b j : ℂ) = omega k (a j : ℂ))
    (k : ℕ) : Divisors ℕ →ᵇ ℝ := ∑' j, offDiagonalTerm a b omega hc he k j

theorem summable_offDiagonalTerm (a b : ℕ → ℝ) (hab : ∀ j, a j ≤ b j)
    (omega : ℕ → ℂ → ℝ) (hc : ∀ k, Continuous (omega k))
    (he : ∀ k j, j ≠ k → omega k (b j : ℂ) = omega k (a j : ℂ))
    (k : ℕ) (B : ℕ → ℝ) (hBs : Summable B) (hB : ∀ j, 0 ≤ B j)
    (hbound : ∀ j, j ≠ k → ∀ x ∈ Icc (a j) (b j),
      |omega k (x : ℂ) - omega k (a j : ℂ)| ≤ B j) :
    Summable (offDiagonalTerm a b omega hc he k) :=
  hBs.of_norm_bounded (norm_offDiagonalTerm_le a b hab omega hc he k B hB hbound)

theorem offDiagonalSeries_uniform_tail (a b : ℕ → ℝ) (hab : ∀ j, a j ≤ b j)
    (omega : ℕ → ℂ → ℝ) (hc : ∀ k, Continuous (omega k))
    (he : ∀ k j, j ≠ k → omega k (b j : ℂ) = omega k (a j : ℂ))
    (k : ℕ) (B : ℕ → ℝ) (hBs : Summable B) (hB : ∀ j, 0 ≤ B j)
    (hbound : ∀ j, j ≠ k → ∀ x ∈ Icc (a j) (b j),
      |omega k (x : ℂ) - omega k (a j : ℂ)| ≤ B j) (n : ℕ) :
    ‖offDiagonalSeries a b omega hc he k -
      ∑ j ∈ Finset.range n, offDiagonalTerm a b omega hc he k j‖ ≤ ∑' j, B (j+n) := by
  have ht := summable_offDiagonalTerm a b hab omega hc he k B hBs hB hbound
  have heq : offDiagonalSeries a b omega hc he k -
      ∑ j ∈ Finset.range n, offDiagonalTerm a b omega hc he k j =
      ∑' j, offDiagonalTerm a b omega hc he k (j+n) := by
    rw [sub_eq_iff_eq_add]
    exact (ht.sum_add_tsum_nat_add n).symm.trans (add_comm _ _)
  rw [heq]
  exact tsum_of_norm_bounded ((summable_nat_add_iff n).mpr hBs).hasSum
    (fun j => norm_offDiagonalTerm_le a b hab omega hc he k B hB hbound (j+n))

#print axioms coordinate_offDiagonal_endpoints
#print axioms coordinate_diagonal_jump
#print axioms continuous_offDiagonalGapFunction
#print axioms offDiagonalGapFunction_left
#print axioms offDiagonalGapFunction_right
#print axioms norm_offDiagonalTerm_le
#print axioms summable_offDiagonalTerm
#print axioms offDiagonalSeries_uniform_tail

end Cantor.InverseSpectral.InfiniteAbel
