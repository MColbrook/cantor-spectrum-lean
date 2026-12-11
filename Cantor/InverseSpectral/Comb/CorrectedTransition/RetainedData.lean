module

public import Cantor.InverseSpectral.Comb.CorrectedTransition.Interior
public import Cantor.InverseSpectral.Comb.FinitePrevertices.PhysicalCombData

/-! # Constructed corrected physical gaps after retaining finite comb slits

The source is an actual finite physical spectrum. The retained comb
preserves its specified slit coordinates exactly and deletes the other
slits. The actual finite-comb realization supplies corrected physical
endpoints, and its genuine inverse gives the normalized transition.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization
open scoped Topology

def retainedComb {M N : ℕ} (G : FiniteGapData M) (e : Fin N → Fin M) (he : StrictMono e) :
    Comb.Data (Fin N) where
  position := fun j => G.finiteSlitBase (e j)
  height := fun j => G.finiteSlitHeight (e j)
  position_pos := fun j => G.finiteSlitBase_pos (e j)
  position_injective := G.finiteSlitBase_strictMono.injective.comp he.injective
  height_nonneg := fun j => (G.finiteSlitHeight_pos (e j)).le
  height_summable := (hasSum_fintype _).summable

theorem domain_subset_retainedComb {M N : ℕ} (G : FiniteGapData M)
    (e : Fin N → Fin M) (he : StrictMono e) :
    G.finiteCombData.domain ⊆ (retainedComb G e he).domain := by
  intro z hz
  exact ⟨hz.1,hz.2.1,fun j hj => hz.2.2 (e j) hj⟩

def correctedTransition {M N : ℕ} (G : FiniteGapData M) (K : FiniteGapData N) : ℂ → ℂ :=
  conformalTransition K.finiteQuasimomentumExtension G.finiteQuasimomentumExtension

theorem exists_actual_retained_transition {M N : ℕ} (G : FiniteGapData M)
    (e : Fin N → Fin M) (he : StrictMono e) :
    ∃ K : FiniteGapData N,
      (∀ j, K.finiteSlitBase j = G.finiteSlitBase (e j)) ∧
      (∀ j, K.finiteSlitHeight j = G.finiteSlitHeight (e j)) ∧
      BijOn K.finiteQuasimomentumExtension upperHalfPlaneSet (retainedComb G e he).domain ∧
      DifferentiableOn ℂ (correctedTransition G K) upperHalfPlaneSet ∧
      MapsTo (correctedTransition G K) upperHalfPlaneSet upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet,
        K.finiteQuasimomentumExtension (correctedTransition G K z) = G.finiteQuasimomentumExtension z) ∧
      Tendsto (fun z => correctedTransition G K z/z)
        (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1) ∧
      (∀ z ∈ upperHalfPlaneSet, z.im ≤ (correctedTransition G K z).im) := by
  let Q := retainedComb G e he
  have hposition : StrictMono Q.position := G.finiteSlitBase_strictMono.comp he
  obtain ⟨K,hbase,hheight,hKU⟩ := Q.exists_actual_finite_gap_data hposition
    (fun j => G.finiteSlitHeight_pos (e j))
  have hGFd : DifferentiableOn ℂ G.finiteQuasimomentumExtension upperHalfPlaneSet :=
    fun z hz => (G.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt
  have hKFd : DifferentiableOn ℂ K.finiteQuasimomentumExtension upperHalfPlaneSet :=
    fun z hz => (K.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt
  have hmap : MapsTo G.finiteQuasimomentumExtension upperHalfPlaneSet Q.domain :=
    fun z hz => domain_subset_retainedComb G e he (G.finiteQuasimomentumExtension_bijOn.mapsTo hz)
  refine ⟨K,hbase,hheight,hKU,?_,?_,?_,?_,?_⟩
  · exact Q.differentiableOn_conformalTransition hKFd hKU hGFd hmap
  · exact Q.conformalTransition_mapsTo hKU hmap
  · exact fun z hz => Q.conformalTransition_equation hKU hmap hz
  · exact Q.tendsto_conformalTransition_div K.continuousOn_finiteQuasimomentumExtension
      hKU K.tendsto_finiteExtension_div_sqrt hmap G.tendsto_finiteExtension_div_sqrt
  · exact Q.conformalTransition_im_ge K.continuousOn_finiteQuasimomentumExtension hKFd
      hKU K.tendsto_finiteExtension_div_sqrt hGFd hmap G.tendsto_finiteExtension_div_sqrt

#print axioms retainedComb
#print axioms domain_subset_retainedComb
#print axioms exists_actual_retained_transition

end Cantor.InverseSpectral.Comb
