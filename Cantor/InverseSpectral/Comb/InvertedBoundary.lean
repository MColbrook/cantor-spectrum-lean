module

public import Cantor.InverseSpectral.Comb.InfinityLocalConnected
public import TauCeti.Analysis.Normed.Field.Inversion
public import Mathlib.Topology.Bornology.BoundedOperation

/-! # The genuinely locally connected frontier of the bounded inverted comb

Inversion about the fixed exterior point -1-i maps the actual compactified
boundary onto the actual frontier of the bounded inverted domain. The
continuous compact surjection transports local connectivity, including the
image of infinity. No boundary extension of a conformal map is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter TauCeti
open scoped Topology BigOperators OnePoint

variable {J : Type*} [Countable J] (D : Comb.Data J)

def exteriorPoint : ℂ := -1-I

theorem exteriorPoint_not_mem_closure : exteriorPoint∉closure D.domain := by
  rw [D.closure_domain]
  intro h
  have hr := h.1
  norm_num [exteriorPoint] at hr

theorem not_isBounded_domain : ¬IsBounded D.domain := by
  intro hb
  have hfront : IsBounded (frontier D.domain) := hb.closure.subset frontier_subset_closure
  rw [D.frontier_domain] at hfront
  exact D.not_isBounded_rightBoundaryTail 0 (hfront.subset inter_subset_left)

def invertedDomain : Set ℂ := (fun z : ℂ=>(z-exteriorPoint)⁻¹) '' D.domain

def boundaryInversion (z : OnePoint D.boundary) : ℂ :=
  z.elim 0 (fun w=>(w.val-exteriorPoint)⁻¹)

theorem continuous_boundaryInversion : Continuous D.boundaryInversion := by
  have hclosed : IsClosed D.boundary := by rw [←D.frontier_domain];exact isClosed_frontier
  apply continuous_iff_continuousAt.mpr
  intro z
  induction z using OnePoint.rec with
  | infty =>
      apply OnePoint.continuousAt_infty'.mpr
      rw [coclosedCompact_eq_cocompact]
      have hval := hclosed.isClosedEmbedding_subtypeVal.tendsto_cocompact
      rw [←Metric.cobounded_eq_cocompact (α:=ℂ)] at hval
      exact tendsto_inv₀_cobounded.comp ((tendsto_sub_const_cobounded exteriorPoint).comp hval)
  | coe w =>
      apply OnePoint.continuousAt_coe.mpr
      apply (continuous_subtypeVal.continuousAt.sub_const exteriorPoint).inv₀
      apply sub_ne_zero.mpr
      intro heq
      apply D.exteriorPoint_not_mem_closure
      rw [←heq]
      have hfront : w.val∈frontier D.domain := by rw [D.frontier_domain];exact w.property
      exact frontier_subset_closure hfront

theorem range_boundaryInversion : Set.range D.boundaryInversion=frontier D.invertedDomain := by
  rw [invertedDomain,frontier_image_inv_sub
    (fun h=>D.exteriorPoint_not_mem_closure (subset_closure h)) D.not_isBounded_domain,D.frontier_domain]
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    induction w using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe w => exact Or.inr ⟨w.val,w.property,rfl⟩
  · rintro (hz | ⟨w,hw,rfl⟩)
    · exact ⟨∞,hz.symm⟩
    · exact ⟨((⟨w,hw⟩:D.boundary):OnePoint D.boundary),rfl⟩

def boundaryInversionToFrontier (z : OnePoint D.boundary) : frontier D.invertedDomain :=
  ⟨D.boundaryInversion z,D.range_boundaryInversion ▸ mem_range_self z⟩

theorem continuous_boundaryInversionToFrontier : Continuous D.boundaryInversionToFrontier :=
  D.continuous_boundaryInversion.subtype_mk _

theorem surjective_boundaryInversionToFrontier : Function.Surjective D.boundaryInversionToFrontier := by
  intro w
  have hw : w.val∈Set.range D.boundaryInversion := D.range_boundaryInversion.symm ▸ w.property
  obtain ⟨z,hz⟩ := hw
  exact ⟨z,Subtype.ext hz⟩

theorem locallyConnected_inverted_frontier : LocallyConnectedSpace (frontier D.invertedDomain) := by
  letI : LocallyConnectedSpace (OnePoint D.boundary) := D.locallyConnected_onePoint_boundary
  have hcont := D.continuous_boundaryInversionToFrontier
  have hsurj := D.surjective_boundaryInversionToFrontier
  have hco : Topology.IsCoinducing D.boundaryInversionToFrontier :=
    Topology.IsCoinducing.of_isClosed_preimage_iff_isClosed (fun S=>by
      constructor
      · intro hS
        have h := hcont.isClosedMap _ hS
        rwa [hsurj.image_preimage] at h
      · intro hS
        exact hS.preimage hcont)
  exact hco.locallyConnectedSpace

#print axioms exteriorPoint_not_mem_closure
#print axioms continuous_boundaryInversion
#print axioms range_boundaryInversion
#print axioms locallyConnected_inverted_frontier

end Cantor.InverseSpectral.Comb.Data
