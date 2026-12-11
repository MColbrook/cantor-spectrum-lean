module

public import Cantor.InverseSpectral.InfiniteAbel.ActualCorrectedAbelConvergence

/-! # Finite Abel homeomorphisms on the full product

The literal extended finite Abel map has zero unretained output. It is
therefore not a product homeomorphism. Here the actual finite Abel
homeomorphism acts on the retained block, and the canonical angle-to-unit
circle homeomorphism acts on the tail. Only retained coordinates are
identified with the literal extended finite map.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Filter Set
open Cantor.InverseSpectral.Realization
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N) (perm : Fin N ≃ Fin N)

def finiteProductAbel (theta : Divisors ℕ) (k : ℕ) : AddCircle (1 : ℝ) :=
  if h : k < N then D.finiteIntrinsicAbelHomeomorph
    (fun i => theta ((perm.symm i).val)) (perm ⟨k, h⟩)
  else angleUnitHomeomorph (theta k)

def finiteProductAbelInverse (t : ℕ → AddCircle (1 : ℝ)) (k : ℕ) : Real.Angle :=
  if h : k < N then D.finiteIntrinsicAbelHomeomorph.symm
    (fun i => t ((perm.symm i).val)) (perm ⟨k, h⟩)
  else angleUnitHomeomorph.symm (t k)

theorem finiteProductAbel_restrict (theta : Divisors ℕ) :
    (fun i : Fin N => finiteProductAbel D perm theta ((perm.symm i).val)) =
      D.finiteIntrinsicAbelHomeomorph (fun i => theta ((perm.symm i).val)) := by
  funext i
  simp only [finiteProductAbel, dif_pos (perm.symm i).isLt]
  exact congrArg (D.finiteIntrinsicAbelHomeomorph (fun i => theta ((perm.symm i).val)))
    (perm.apply_symm_apply i)

theorem finiteProductAbelInverse_restrict (t : ℕ → AddCircle (1 : ℝ)) :
    (fun i : Fin N => finiteProductAbelInverse D perm t ((perm.symm i).val)) =
      D.finiteIntrinsicAbelHomeomorph.symm (fun i => t ((perm.symm i).val)) := by
  funext i
  simp only [finiteProductAbelInverse, dif_pos (perm.symm i).isLt]
  exact congrArg (D.finiteIntrinsicAbelHomeomorph.symm (fun i => t ((perm.symm i).val)))
    (perm.apply_symm_apply i)

def finiteProductAbelHomeomorph : Divisors ℕ ≃ₜ (ℕ → AddCircle (1 : ℝ)) where
  toFun := finiteProductAbel D perm
  invFun := finiteProductAbelInverse D perm
  left_inv theta := by
    funext k
    by_cases hk : k < N
    · rw [finiteProductAbelInverse, dif_pos hk, finiteProductAbel_restrict,
        Homeomorph.symm_apply_apply]
      exact congrArg (fun i : Fin N => theta i.val) (perm.symm_apply_apply ⟨k, hk⟩)
    · simp only [finiteProductAbelInverse, dif_neg hk, finiteProductAbel,
        Homeomorph.symm_apply_apply]
  right_inv t := by
    funext k
    by_cases hk : k < N
    · rw [finiteProductAbel, dif_pos hk, finiteProductAbelInverse_restrict,
        Homeomorph.apply_symm_apply]
      exact congrArg (fun i : Fin N => t i.val) (perm.symm_apply_apply ⟨k, hk⟩)
    · simp only [finiteProductAbel, dif_neg hk, finiteProductAbelInverse,
        Homeomorph.apply_symm_apply]
  continuous_toFun := by
    apply continuous_pi
    intro k
    by_cases hk : k < N
    · simp only [finiteProductAbel, dif_pos hk]
      exact (continuous_apply (perm ⟨k, hk⟩)).comp
        (D.finiteIntrinsicAbelHomeomorph.continuous.comp
          (continuous_pi (fun i => continuous_apply ((perm.symm i).val))))
    · simp only [finiteProductAbel, dif_neg hk]
      exact angleUnitHomeomorph.continuous.comp (continuous_apply k)
  continuous_invFun := by
    apply continuous_pi
    intro k
    by_cases hk : k < N
    · simp only [finiteProductAbelInverse, dif_pos hk]
      exact (continuous_apply (perm ⟨k, hk⟩)).comp
        (D.finiteIntrinsicAbelHomeomorph.symm.continuous.comp
          (continuous_pi (fun i => continuous_apply ((perm.symm i).val))))
    · simp only [finiteProductAbelInverse, dif_neg hk]
      exact angleUnitHomeomorph.symm.continuous.comp (continuous_apply k)

theorem finiteProductAbelHomeomorph_retained (theta : Divisors ℕ) (k : ℕ) (hk : k < N) :
    finiteProductAbelHomeomorph D perm theta k =
      D.finiteIntrinsicAbelMap (fun i => theta ((perm.symm i).val)) (perm ⟨k, hk⟩) := by
  change finiteProductAbel D perm theta k = _
  rw [finiteProductAbel, dif_pos hk, D.finiteIntrinsicAbelMap_eq_homeomorph]

theorem finiteProductAbelHomeomorph_tail (theta : Divisors ℕ) (k : ℕ) (hk : N ≤ k) :
    finiteProductAbelHomeomorph D perm theta k = angleUnitHomeomorph (theta k) := by
  exact dif_neg (Nat.not_lt.mpr hk)

theorem finiteProductAbelHomeomorph_eq_extended_retained {M : ℕ → ℕ}
    (K : ∀ n, FiniteGapData (M n)) (perms : ∀ n, Fin (M n) ≃ Fin (M n))
    (n k : ℕ) (hk : k < M n) (theta : Divisors ℕ) :
    finiteProductAbelHomeomorph (K n) (perms n) theta k =
      extendedFiniteAbelMap K perms n theta k := by
  rw [extendedFiniteAbelMap_eq_intrinsic K perms n k hk]
  exact finiteProductAbelHomeomorph_retained _ _ _ _ hk

#print axioms finiteProductAbelHomeomorph
#print axioms finiteProductAbelHomeomorph_retained
#print axioms finiteProductAbelHomeomorph_tail
#print axioms finiteProductAbelHomeomorph_eq_extended_retained

end Cantor.InverseSpectral.InfiniteAbel
