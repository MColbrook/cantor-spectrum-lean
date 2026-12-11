module

public import Cantor.InverseSpectral.InfiniteAbel.PrefixFiniteCompatibility
public import Cantor.InverseSpectral.InfiniteAbel.CompactSurjectivity

/-! # Genuine surjectivity of the constructed infinite Abel map

The exact finite intrinsic homeomorphism solves each finite set of
character coordinates. Exact finite-prefix compatibility and the proved
uniform character convergence pass those solutions through genuine
compactness of the product divisor torus. This proves surjectivity from
the original homogeneous data; injectivity and DCT remain separate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open scoped Topology ENNReal BigOperators BoundedContinuousFunction

def finiteStageAbelMap (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
    (N : ℕ) (theta : Divisors ℕ) (k : ℕ) : AddCircle (1 : ℝ) :=
  if h : k < N then (D N).finiteIntrinsicAbelMap
    (fun i => theta (((labels N).symm i).val)) (labels N ⟨k, h⟩) else 0

theorem finiteStageAbelMap_finite_solutions (D : ∀ n, FiniteGapData n)
    (labels : ∀ n, Fin n ≃ Fin n) (N : ℕ) (t : ℕ → AddCircle (1 : ℝ)) :
    ∃ theta : Divisors ℕ, ∀ k : ℕ, k < N → finiteStageAbelMap D labels N theta k = t k := by
  classical
  obtain ⟨d, hd⟩ := (D N).bijective_finiteIntrinsicAbelMap.surjective
    (fun i => t (((labels N).symm i).val))
  let theta : Divisors ℕ := fun j => if h : j < N then d (labels N ⟨j, h⟩) else 0
  have hrestrict : (fun i : Fin N => theta (((labels N).symm i).val)) = d := by
    funext i
    simp only [theta, dif_pos (((labels N).symm i).isLt)]
    exact congrArg d ((labels N).apply_symm_apply i)
  refine ⟨theta, fun k hk => ?_⟩
  rw [finiteStageAbelMap, dif_pos hk, hrestrict, hd]
  simp

variable {E : Set ℝ} (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  (enum : ℕ ≃ ComplementaryGap E) (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ c ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa * r) ≤ volume (E ∩ Ioo (c-r) (c+r)))

include ha hb hmin in
theorem finiteStageAbelMap_prefix (k n : ℕ) (theta : Divisors ℕ) :
    finiteStageAbelMap D labels (n+k+1) theta k =
      prefixActualAbelMap hmin enum D labels ha hb n theta k := by
  rw [finiteStageAbelMap, dif_pos (show k < n+k+1 by omega)]
  exact (prefixActualAbelMap_eq_finiteIntrinsic hmin enum D labels ha hb k n theta).symm

variable {G : ℝ} (hG : ∀ n, (∑ j : Fin n, ((D n).right j - (D n).left j)) ≤ G)

include hG in
theorem tendstoUniformly_finiteStageAbel_coordinate (k : ℕ) :
    TendstoUniformly (fun N theta => finiteStageAbelMap D labels N theta k)
      (fun theta => actualInfiniteAbelMap hE hmin hU enum D labels ha hb hk hk1 hden theta k) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro epsilon hepsilon
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp
    (Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_prefixActualAbel_coordinate hE hmin hU enum D labels ha hb hk hk1 hden hG k)
      epsilon hepsilon)
  apply eventually_atTop.mpr
  refine ⟨n0+k+1, fun N hN theta => ?_⟩
  let n := N-k-1
  have hEq : n+k+1 = N := by dsimp only [n]; omega
  rw [← hEq, finiteStageAbelMap_prefix hmin enum D labels ha hb]
  exact hn0 n (by dsimp only [n]; omega) theta

include hG in
theorem surjective_actualInfiniteAbelMap :
    Function.Surjective (actualInfiniteAbelMap hE hmin hU enum D labels ha hb hk hk1 hden) := by
  apply surjective_of_finite_coordinate_solutions
    (continuous_actualInfiniteAbelMap hE hmin hU enum D labels ha hb hk hk1 hden)
    (finiteStageAbelMap D labels) (finiteStageAbelMap_finite_solutions D labels)
  exact fun k => tendstoUniformly_finiteStageAbel_coordinate hE hmin hU enum D labels ha hb hk hk1 hden hG k

#print axioms finiteStageAbelMap_finite_solutions
#print axioms finiteStageAbelMap_prefix
#print axioms tendstoUniformly_finiteStageAbel_coordinate
#print axioms surjective_actualInfiniteAbelMap

end Cantor.InverseSpectral.InfiniteAbel
