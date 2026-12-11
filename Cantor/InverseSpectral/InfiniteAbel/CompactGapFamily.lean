module

public import Cantor.InverseSpectral.InfiniteAbel.CompactDivisorGeometry

/-! # The actual compactified complementary gaps are pairwise disjoint

The reciprocal inverse sends every point of the reversed compact gap
back to the literal original gap. Actual original gap disjointness then
gives pairwise disjointness of the entire compact family, as required
for the signed divisor-phase identity.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Set
open Cantor.MainAssembly Cantor.InverseSpectral.DirectCauchy

theorem decompactification_mem_gap {E : Set ℝ} (hmin : IsLeast E 0) (g : ComplementaryGap E)
    {t : ℝ} (ht : t∈Ioo (spectralCompactification g.right) (spectralCompactification g.left)) :
    spectralDecompactification t∈g.carrier := by
  have ha0 : 0≤g.left := hmin.2 g.left_mem
  have hb0 : 0≤g.right := hmin.2 g.right_mem
  have ht0 : 0<t := (spectralCompactification_pos hb0).trans ht.1
  have h1 : 1<t*(g.right+1) := by
    have h := ht.1
    rw [spectralCompactification,inv_eq_one_div,div_lt_iff₀ (by linarith : 0<g.right+1)] at h
    exact h
  have h2 : t*(g.left+1)<1 := by
    have h := ht.2
    rw [spectralCompactification,inv_eq_one_div,lt_div_iff₀ (by linarith : 0<g.left+1)] at h
    exact h
  have hleft : g.left+1<t⁻¹ := by
    rw [inv_eq_one_div,lt_div_iff₀ ht0]
    nlinarith
  have hright : t⁻¹<g.right+1 := by
    rw [inv_eq_one_div,div_lt_iff₀ ht0]
    nlinarith
  change g.left<t⁻¹-1 ∧ t⁻¹-1<g.right
  constructor <;> linarith

theorem pairwise_disjoint_compactified_gaps {E : Set ℝ} (hmin : IsLeast E 0)
    (enum : ℕ≃ComplementaryGap E) :
    Pairwise (fun i j=>Disjoint
      (Ioo (spectralCompactification (enum i).right) (spectralCompactification (enum i).left))
      (Ioo (spectralCompactification (enum j).right) (spectralCompactification (enum j).left))) := by
  intro i j hne
  apply Set.disjoint_left.mpr
  intro t hi hj
  exact hne (enum.injective (ComplementaryGap.eq_of_mem_inter
    (decompactification_mem_gap hmin (enum i) hi) (decompactification_mem_gap hmin (enum j) hj)))

#print axioms decompactification_mem_gap
#print axioms pairwise_disjoint_compactified_gaps

end Cantor.InverseSpectral.InfiniteAbel
