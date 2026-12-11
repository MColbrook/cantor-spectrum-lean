module

public import Cantor.InverseSpectral.InfiniteAbel.ExtendedFiniteCoordinates
public import Cantor.InverseSpectral.InfiniteAbel.PrefixFiniteCompatibility

/-! # Exact genuine finite intrinsic interpretation for varying physical endpoints

The countably extended finite Abel sum has literal finite support. Its
retained coordinates agree exactly with the genuine finite intrinsic Abel
homeomorphism after the actual physical labels are relabelled. The proof
allows arbitrary actual finite endpoint data at each stage.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set Cantor.InverseSpectral.Realization
open scoped Topology BigOperators BoundedContinuousFunction

variable {N : ℕ → ℕ} (D : ∀ n, FiniteGapData (N n)) (labels : ∀ n, Fin (N n) ≃ Fin (N n))

theorem extendedFinite_offDiagonalSeries_eq_sum (n k : ℕ) :
    offDiagonalSeries (extendedFiniteLeft D labels n) (extendedFiniteRight D labels n)
      (extendedFiniteCoordinate D labels n) (continuous_extendedFiniteCoordinate D labels n)
      (extendedFiniteCoordinate_offDiagonal D labels n) k =
      ∑ j ∈ Finset.range (N n), offDiagonalTerm (extendedFiniteLeft D labels n) (extendedFiniteRight D labels n)
        (extendedFiniteCoordinate D labels n) (continuous_extendedFiniteCoordinate D labels n)
        (extendedFiniteCoordinate_offDiagonal D labels n) k j := by
  apply tsum_eq_sum
  intro j hj
  exact extendedFinite_offDiagonalTerm_eq_zero D labels n k j
    (by simpa only [Finset.mem_range, not_lt] using hj)

theorem extendedFinite_character_eq_gap_sum (n k : ℕ) (hk : k < N n) (theta : Divisors ℕ) :
    coordinateCharacterMap (extendedFiniteLeft D labels n) (extendedFiniteRight D labels n)
      (extendedFiniteCoordinate D labels n) (continuous_extendedFiniteCoordinate D labels n)
      (extendedFiniteCoordinate_offDiagonal D labels n) theta k =
      ∑ j ∈ Finset.range (N n), gapCircleContribution (extendedFiniteLeft D labels n j)
        (extendedFiniteRight D labels n j) (fun x => extendedFiniteCoordinate D labels n k (x : ℂ))
        (if k = j then 1 else 0) (theta j) := by
  rw [sum_gapCharacters (extendedFiniteLeft D labels n) (extendedFiniteRight D labels n)
    (extendedFiniteCoordinate D labels n) (continuous_extendedFiniteCoordinate D labels n)
    (extendedFiniteCoordinate_offDiagonal D labels n) (Finset.range (N n)) k
    (by simpa only [Finset.mem_range] using hk) theta]
  change _ + (offDiagonalSeries _ _ _ _ _ k theta : AddCircle (1 : ℝ)) = _
  rw [extendedFinite_offDiagonalSeries_eq_sum D labels n k]
  have hval := map_sum (BoundedContinuousFunction.evalCLM ℝ theta)
    (fun j => offDiagonalTerm (extendedFiniteLeft D labels n) (extendedFiniteRight D labels n)
      (extendedFiniteCoordinate D labels n) (continuous_extendedFiniteCoordinate D labels n)
      (extendedFiniteCoordinate_offDiagonal D labels n) k j) (Finset.range (N n))
  exact congrArg (fun r : ℝ =>
    gapCircleContribution (extendedFiniteLeft D labels n k) (extendedFiniteRight D labels n k)
      (fun x => extendedFiniteCoordinate D labels n k (x : ℂ)) 1 (theta k) + (r : AddCircle (1 : ℝ))) hval

theorem extendedFinite_character_eq_intrinsic (n k : ℕ) (hk : k < N n) (theta : Divisors ℕ) :
    coordinateCharacterMap (extendedFiniteLeft D labels n) (extendedFiniteRight D labels n)
      (extendedFiniteCoordinate D labels n) (continuous_extendedFiniteCoordinate D labels n)
      (extendedFiniteCoordinate_offDiagonal D labels n) theta k =
      (D n).finiteIntrinsicAbelMap (fun i => theta (((labels n).symm i).val)) (labels n ⟨k, hk⟩) := by
  classical
  rw [extendedFinite_character_eq_gap_sum D labels n k hk theta]
  let ik : Fin (N n) := ⟨k, hk⟩
  have homega : (D n).firstKindNormalizedBoundary (labels n ik) =
      fun x : ℝ => extendedFiniteCoordinate D labels n k (x : ℂ) := by
    funext x
    simp only [extendedFiniteCoordinate, dif_pos hk]
    exact ((D n).normalizedHarmonicCoordinate_ofReal (labels n ik) x).symm
  change _ = ∑ i : Fin (N n), gapCircleContribution ((D n).left i) ((D n).right i)
    ((D n).firstKindNormalizedBoundary (labels n ik))
    (if labels n ik = i then 1 else 0) (theta (((labels n).symm i).val))
  rw [← (labels n).sum_comp (fun i => gapCircleContribution ((D n).left i) ((D n).right i)
    ((D n).firstKindNormalizedBoundary (labels n ik))
    (if labels n ik = i then 1 else 0) (theta (((labels n).symm i).val)))]
  simp only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, homega]
  have hif (j : Fin (N n)) : (if ik = j then (1 : ℤ) else 0) = if k = j.val then 1 else 0 := by
    simp only [Fin.ext_iff, ik]
  simp_rw [hif]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp only [extendedFiniteLeft, extendedFiniteRight, dif_pos j.isLt]

#print axioms extendedFinite_offDiagonalSeries_eq_sum
#print axioms extendedFinite_character_eq_gap_sum
#print axioms extendedFinite_character_eq_intrinsic

end Cantor.InverseSpectral.InfiniteAbel
