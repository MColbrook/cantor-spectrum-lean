module

public import Cantor.InverseSpectral.InfiniteAbel.MovingAbelSeriesConvergence

/-! # Genuine finite coordinate families on a common countable divisor product

Actual finite physical gaps are relabelled by their original retained
indices. Missing gaps have both endpoints zero, so their two-sheet terms
vanish literally. Missing output coordinates are the zero function.
Every off-diagonal endpoint identity is proved from the genuine finite
period identity; no artificial jump condition is supplied.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Set Cantor.InverseSpectral.Realization
open scoped Topology BigOperators BoundedContinuousFunction

variable {N : ℕ → ℕ} (D : ∀ n, FiniteGapData (N n)) (labels : ∀ n, Fin (N n) ≃ Fin (N n))

def extendedFiniteLeft (n j : ℕ) : ℝ :=
  if h : j < N n then (D n).left (labels n ⟨j, h⟩) else 0

def extendedFiniteRight (n j : ℕ) : ℝ :=
  if h : j < N n then (D n).right (labels n ⟨j, h⟩) else 0

def extendedFiniteCoordinate (n k : ℕ) : ℂ → ℝ :=
  if h : k < N n then (D n).normalizedHarmonicCoordinate (labels n ⟨k, h⟩) else fun _ => 0

theorem continuous_extendedFiniteCoordinate (n k : ℕ) :
    Continuous (extendedFiniteCoordinate D labels n k) := by
  unfold extendedFiniteCoordinate
  split_ifs with hk
  · exact (D n).continuous_normalizedHarmonicCoordinate _
  · exact continuous_const

theorem extendedFiniteLeft_le_right (n j : ℕ) :
    extendedFiniteLeft D labels n j ≤ extendedFiniteRight D labels n j := by
  unfold extendedFiniteLeft extendedFiniteRight
  split_ifs with hj
  · exact ((D n).width_pos _).le
  · exact le_rfl

theorem extendedFiniteCoordinate_offDiagonal (n k j : ℕ) (hj : j ≠ k) :
    extendedFiniteCoordinate D labels n k (extendedFiniteRight D labels n j : ℂ) =
      extendedFiniteCoordinate D labels n k (extendedFiniteLeft D labels n j : ℂ) := by
  classical
  by_cases hk : k < N n
  · by_cases hjn : j < N n
    · simp only [extendedFiniteCoordinate, extendedFiniteLeft, extendedFiniteRight, dif_pos hk, dif_pos hjn]
      rw [(D n).normalizedHarmonicCoordinate_ofReal, (D n).normalizedHarmonicCoordinate_ofReal]
      have hne : labels n ⟨k, hk⟩ ≠ labels n ⟨j, hjn⟩ :=
        fun h => hj (congrArg Fin.val ((labels n).injective h)).symm
      have h := (D n).firstKindNormalizedBoundary_gap_increment (labels n ⟨k, hk⟩) (labels n ⟨j, hjn⟩)
      rw [ite_eq_right hne] at h
      exact sub_eq_zero.mp h
    · simp only [extendedFiniteLeft, extendedFiniteRight, dif_neg hjn]
  · simp only [extendedFiniteCoordinate, dif_neg hk]

theorem extendedFinite_offDiagonalTerm_eq_zero (n k j : ℕ) (hj : N n ≤ j) :
    offDiagonalTerm (extendedFiniteLeft D labels n) (extendedFiniteRight D labels n)
      (extendedFiniteCoordinate D labels n) (continuous_extendedFiniteCoordinate D labels n)
      (extendedFiniteCoordinate_offDiagonal D labels n) k j = 0 := by
  have hjn : ¬ j < N n := not_lt.mpr hj
  apply BoundedContinuousFunction.ext
  intro theta
  change signedGapArc (extendedFiniteLeft D labels n j) (extendedFiniteRight D labels n j)
    (offDiagonalGapFunction (extendedFiniteLeft D labels n) (extendedFiniteCoordinate D labels n) k j) (theta j) = 0
  simp only [extendedFiniteLeft, extendedFiniteRight, dif_neg hjn]
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let t : ℝ := AddCircle.equivIco (2 * Real.pi) 0 (theta j)
  change signedGapPath 0 0
    (offDiagonalGapFunction (extendedFiniteLeft D labels n) (extendedFiniteCoordinate D labels n) k j) t = 0
  simp [signedGapPath, realGapNode, offDiagonalGapFunction, extendedFiniteLeft, hjn]

#print axioms continuous_extendedFiniteCoordinate
#print axioms extendedFiniteLeft_le_right
#print axioms extendedFiniteCoordinate_offDiagonal
#print axioms extendedFinite_offDiagonalTerm_eq_zero

end Cantor.InverseSpectral.InfiniteAbel
