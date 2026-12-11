module

public import Cantor.InverseSpectral.Comb.CorrectedTransition.EndpointEstimate
public import Cantor.InverseSpectral.Comb.FiniteGapBudget

/-! # Exact corrected gap increments and their finite sum

A retained source slit contributes exactly its corrected physical gap
width. A deleted source slit contributes zero, because its two ordinary
inverse endpoint values coincide. Injectivity of the retained indexing
then identifies the complete source increment sum with the corrected
physical gap-width sum.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set
open Cantor.InverseSpectral.Realization
open scoped BigOperators

def correctedGapIncrement {M N : ℕ} (G : FiniteGapData M) (K : FiniteGapData N) (j : Fin M) : ℝ :=
  K.rightBoundaryInverse (G.finiteSlitBase j)-K.leftBoundaryInverse (G.finiteSlitBase j)

theorem correctedGapIncrement_retained {M N : ℕ} (G : FiniteGapData M) (K : FiniteGapData N)
    (e : Fin N → Fin M) (hbase : ∀ k, K.finiteSlitBase k = G.finiteSlitBase (e k)) (k : Fin N) :
    correctedGapIncrement G K (e k) = K.right k-K.left k := by
  rw [correctedGapIncrement,← hbase k,K.rightBoundaryInverse_at_base,K.leftBoundaryInverse_at_base]

theorem correctedGapIncrement_deleted {M N : ℕ} (G : FiniteGapData M) (K : FiniteGapData N)
    (e : Fin N → Fin M) (hbase : ∀ k, K.finiteSlitBase k = G.finiteSlitBase (e k))
    {j : Fin M} (hnot : ∀ k, e k ≠ j) : correctedGapIncrement G K j = 0 := by
  have hnotbase : ∀ k, G.finiteSlitBase j ≠ K.finiteSlitBase k := by
    intro k hj
    have heq : j = e k := G.finiteSlitBase_strictMono.injective (hj.trans (hbase k))
    exact hnot k heq.symm
  have hordinary := K.boundaryInverse_eq_ordinary hnotbase
  simp only [correctedGapIncrement,hordinary.1,hordinary.2,sub_self]

theorem sum_correctedGapIncrement {M N : ℕ} (G : FiniteGapData M) (K : FiniteGapData N)
    (e : Fin N → Fin M) (he : Function.Injective e)
    (hbase : ∀ k, K.finiteSlitBase k = G.finiteSlitBase (e k)) :
    (∑ j : Fin M, correctedGapIncrement G K j) = ∑ k : Fin N, (K.right k-K.left k) := by
  let S : Finset (Fin M) := Finset.univ.image e
  have hsum : (∑ j ∈ S, correctedGapIncrement G K j) = ∑ j : Fin M, correctedGapIncrement G K j := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro j hj hjS
    apply correctedGapIncrement_deleted G K e hbase
    intro k hk
    exact hjS (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,hk⟩)
  calc
    _ = ∑ j ∈ S, correctedGapIncrement G K j := hsum.symm
    _ = ∑ k : Fin N, correctedGapIncrement G K (e k) :=
      Finset.sum_image (fun i hi j hj hij => he hij)
    _ = _ := Finset.sum_congr rfl (fun k _ => correctedGapIncrement_retained G K e hbase k)

theorem domain_subset_physical_corrected {M N : ℕ} (G : FiniteGapData M) (K : FiniteGapData N)
    (e : Fin N → Fin M) (hbase : ∀ k, K.finiteSlitBase k = G.finiteSlitBase (e k))
    (hheight : ∀ k, K.finiteSlitHeight k = G.finiteSlitHeight (e k)) :
    G.finiteCombData.domain ⊆ K.finiteCombData.domain := by
  intro z hz
  refine ⟨hz.1,hz.2.1,fun k hk => ?_⟩
  change K.finiteSlitHeight k < z.im
  rw [hheight k]
  exact hz.2.2 (e k) (hk.trans (hbase k))

#print axioms correctedGapIncrement_retained
#print axioms correctedGapIncrement_deleted
#print axioms sum_correctedGapIncrement
#print axioms domain_subset_physical_corrected

end Cantor.InverseSpectral.Comb
