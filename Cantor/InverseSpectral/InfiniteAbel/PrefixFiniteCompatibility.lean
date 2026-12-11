module

public import Cantor.InverseSpectral.InfiniteAbel.GapCharacterIdentity
public import Cantor.InverseSpectral.InfiniteAbel.PrefixCharacterConvergence
public import Cantor.InverseSpectral.InfiniteAbel.FiniteIntrinsicHomeomorph

/-! # Exact finite intrinsic interpretation of each genuine prefix character

The off-diagonal Banach sum has literal finite support. Its real signed
terms agree exactly with the corresponding harmonic gap characters.
Relabelling the actual finite gaps therefore identifies each prefix
coordinate with the already proved genuine finite intrinsic Abel map.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open scoped Topology ENNReal BigOperators BoundedContinuousFunction

theorem sum_gapCharacters (a b : ℕ → ℝ) (omega : ℕ → ℂ → ℝ)
    (hc : ∀ k, Continuous (omega k))
    (he : ∀ k j, j ≠ k → omega k (b j : ℂ) = omega k (a j : ℂ))
    (S : Finset ℕ) (k : ℕ) (hk : k ∈ S) (theta : Divisors ℕ) :
    (∑ j ∈ S, gapCircleContribution (a j) (b j) (fun x => omega k (x : ℂ))
      (if k = j then 1 else 0) (theta j)) =
      gapCircleContribution (a k) (b k) (fun x => omega k (x : ℂ)) 1 (theta k) +
        ((∑ j ∈ S, offDiagonalTerm a b omega hc he k j theta : ℝ) : AddCircle (1 : ℝ)) := by
  classical
  simp_rw [gapCircleContribution_eq_diagonal_add_offDiagonal a b omega hc he]
  rw [Finset.sum_add_distrib, ← coe_sum_unitCircle]
  simp only [Finset.sum_ite_eq', hk, ite_true]

variable {E : Set ℝ} (hmin : IsLeast E 0) (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)

theorem prefixActualAbelMap_eq_gap_sum (k n : ℕ) (theta : Divisors ℕ) :
    prefixActualAbelMap hmin enum D labels ha hb n theta k =
      ∑ j ∈ Finset.range (n+k+1), gapCircleContribution (enum j).left (enum j).right
        (fun x => prefixCoordinateFamily enum D labels n k (x : ℂ))
        (if k = j then 1 else 0) (theta j) := by
  rw [sum_gapCharacters (fun j => (enum j).left) (fun j => (enum j).right)
    (prefixCoordinateFamily enum D labels n)
    (continuous_prefixCoordinateFamily enum D labels n)
    (prefixCoordinateFamily_offDiagonal hmin enum D labels ha hb n)
    (Finset.range (n+k+1)) k (by simp only [Finset.mem_range]; omega) theta]
  change _ + (offDiagonalSeries _ _ _ _ _ k theta : AddCircle (1 : ℝ)) = _
  rw [prefix_offDiagonalSeries_eq_finite_sum enum D labels ha hb hmin k n]
  have hval := map_sum (BoundedContinuousFunction.evalCLM ℝ theta)
    (fun j => offDiagonalTerm (fun l => (enum l).left) (fun l => (enum l).right)
      (prefixCoordinateFamily enum D labels n)
      (continuous_prefixCoordinateFamily enum D labels n)
      (prefixCoordinateFamily_offDiagonal hmin enum D labels ha hb n) k j)
    (Finset.range (n+k+1))
  exact congrArg (fun r : ℝ =>
    gapCircleContribution (enum k).left (enum k).right
      (fun x => prefixCoordinateFamily enum D labels n k (x : ℂ)) 1 (theta k) +
      (r : AddCircle (1 : ℝ))) hval

theorem prefixActualAbelMap_eq_finiteIntrinsic (k n : ℕ) (theta : Divisors ℕ) :
    prefixActualAbelMap hmin enum D labels ha hb n theta k =
      (D (n+k+1)).finiteIntrinsicAbelMap
        (fun i => theta (((labels (n+k+1)).symm i).val))
        (labels (n+k+1) ⟨k, by omega⟩) := by
  classical
  rw [prefixActualAbelMap_eq_gap_sum hmin enum D labels ha hb k n theta]
  let m := n+k+1
  let ik : Fin m := ⟨k, by dsimp [m]; omega⟩
  have homega : (D m).firstKindNormalizedBoundary (labels m ik) =
      fun x : ℝ => prefixCoordinateFamily enum D labels n k (x : ℂ) := by
    funext x
    exact ((D m).normalizedHarmonicCoordinate_ofReal (labels m ik) x).symm
  change _ = ∑ i : Fin m, gapCircleContribution ((D m).left i) ((D m).right i)
    ((D m).firstKindNormalizedBoundary (labels m ik))
    (if labels m ik = i then 1 else 0) (theta (((labels m).symm i).val))
  rw [← (labels m).sum_comp (fun i => gapCircleContribution ((D m).left i) ((D m).right i)
    ((D m).firstKindNormalizedBoundary (labels m ik))
    (if labels m ik = i then 1 else 0) (theta (((labels m).symm i).val)))]
  simp only [ha, hb, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, homega]
  have hif (j : Fin m) : (if ik = j then (1 : ℤ) else 0) = if k = j.val then 1 else 0 := by
    simp only [Fin.ext_iff, ik]
  simp_rw [hif]
  exact (Fin.sum_univ_eq_sum_range (fun j => gapCircleContribution (enum j).left (enum j).right
    (fun x => prefixCoordinateFamily enum D labels n k (x : ℂ))
    (if k = j then 1 else 0) (theta j)) m).symm

#print axioms sum_gapCharacters
#print axioms prefixActualAbelMap_eq_gap_sum
#print axioms prefixActualAbelMap_eq_finiteIntrinsic

end Cantor.InverseSpectral.InfiniteAbel
