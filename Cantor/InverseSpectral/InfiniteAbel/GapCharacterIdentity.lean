module

public import Cantor.InverseSpectral.InfiniteAbel.FinitePrefixSupport

/-! # Exact agreement of the real two-sheet terms with the literal gap characters

The off-diagonal winding is zero and its real signed lift is exactly the
ordinary harmonic gap contribution. The diagonal real term is identically
zero. These are literal identities of the formulas on both semicircles,
including the quotient endpoint identifications.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Set
open scoped Topology BigOperators BoundedContinuousFunction

theorem gapCircleContribution_zero_winding (a b : ℝ) (f : ℝ → ℝ) (theta : Real.Angle) :
    gapCircleContribution a b f 0 theta =
      (signedGapArc a b (fun x => (f x-f a)/2) theta : AddCircle (1 : ℝ)) := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let t : ℝ := AddCircle.equivIco (2 * Real.pi) 0 theta
  change (normalizedGapPath a b f 0 t : AddCircle (1 : ℝ)) =
    (signedGapPath a b (fun x => (f x-f a)/2) t : AddCircle (1 : ℝ))
  congr 1
  simp only [normalizedGapPath, signedGapPath, Int.cast_zero]
  split_ifs <;> ring

variable (a b : ℕ → ℝ) (omega : ℕ → ℂ → ℝ)
  (hc : ∀ k, Continuous (omega k))
  (he : ∀ k j, j ≠ k → omega k (b j : ℂ) = omega k (a j : ℂ))

theorem offDiagonalTerm_diagonal (k : ℕ) : offDiagonalTerm a b omega hc he k k = 0 := by
  apply BoundedContinuousFunction.ext
  intro theta
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let t : ℝ := AddCircle.equivIco (2 * Real.pi) 0 (theta k)
  change signedGapPath (a k) (b k) (offDiagonalGapFunction a omega k k) t = 0
  simp only [signedGapPath, offDiagonalGapFunction, ite_true, neg_zero, ite_self]

theorem offDiagonalTerm_coe_eq_gap (k j : ℕ) (hj : j ≠ k) (theta : Divisors ℕ) :
    (offDiagonalTerm a b omega hc he k j theta : AddCircle (1 : ℝ)) =
      gapCircleContribution (a j) (b j) (fun x => omega k (x : ℂ)) 0 (theta j) := by
  rw [gapCircleContribution_zero_winding]
  change (signedGapArc (a j) (b j) (offDiagonalGapFunction a omega k j) (theta j) : AddCircle (1 : ℝ)) = _
  have heq : offDiagonalGapFunction a omega k j =
      fun x : ℝ => (omega k (x : ℂ) - omega k (a j : ℂ))/2 := by
    funext x
    exact ite_eq_right hj
  rw [heq]

theorem gapCircleContribution_eq_diagonal_add_offDiagonal (k j : ℕ) (theta : Divisors ℕ) :
    gapCircleContribution (a j) (b j) (fun x => omega k (x : ℂ))
      (if k = j then 1 else 0) (theta j) =
      (if j = k then gapCircleContribution (a k) (b k) (fun x => omega k (x : ℂ)) 1 (theta k) else 0) +
        (offDiagonalTerm a b omega hc he k j theta : AddCircle (1 : ℝ)) := by
  classical
  by_cases hj : j = k
  · subst j
    simp [offDiagonalTerm_diagonal]
  · rw [ite_eq_right hj, ite_eq_right (Ne.symm hj), zero_add,
      offDiagonalTerm_coe_eq_gap a b omega hc he k j hj theta]

#print axioms gapCircleContribution_zero_winding
#print axioms offDiagonalTerm_diagonal
#print axioms offDiagonalTerm_coe_eq_gap
#print axioms gapCircleContribution_eq_diagonal_add_offDiagonal

end Cantor.InverseSpectral.InfiniteAbel
