module

public import Cantor.InverseSpectral.Comb.InfinityTails
public import Mathlib.Topology.Connected.LocallyConnected

/-! # Connected open neighborhoods at the compactified comb boundary's infinity

The two unbounded connected tails meet after adjoining infinity. Their
complement is the proved compact boundary rectangle. This yields actual
connected open neighborhoods in the one-point compactification.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter
open scoped Topology BigOperators OnePoint

variable {J : Type*} [Countable J] (D : Comb.Data J)

def compactifiedTail (R : ℝ) : Set (OnePoint D.boundary) :=
  insert ∞ (((↑) : D.boundary→OnePoint D.boundary) '' D.boundaryTail R)

theorem infty_mem_closure_coe_of_unbounded (s : Set D.boundary)
    (hs : ¬IsBounded (Subtype.val '' s : Set ℂ)) :
    (∞ : OnePoint D.boundary)∈closure (((↑) : D.boundary→OnePoint D.boundary) '' s) := by
  apply _root_.mem_closure_iff.mpr
  intro O hO hInf
  obtain ⟨K,⟨hKcl,hK⟩,hKO⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp (hO.mem_nhds hInf)
  by_contra hn
  have hsK : s⊆K := by
    intro x hx
    by_contra hxK
    exact hn ⟨(x:OnePoint D.boundary),hKO (Or.inl ⟨x,hxK,rfl⟩),⟨x,hx,rfl⟩⟩
  exact hs ((hK.image continuous_subtypeVal).isBounded.subset (Set.image_mono hsK))

theorem isOpen_compactifiedTail {R : ℝ} (hR : 0≤R) : IsOpen (D.compactifiedTail R) := by
  apply (OnePoint.isOpen_iff_of_mem (show (∞ : OnePoint D.boundary)∈D.compactifiedTail R from mem_insert _ _)).mpr
  have hpre : ((↑) : D.boundary→OnePoint D.boundary) ⁻¹' D.compactifiedTail R=D.boundaryTail R := by
    ext z
    simp [compactifiedTail]
  rw [hpre]
  have hop : IsOpen (D.boundaryTail R) :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtypeVal)).union
      (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtypeVal))
  exact ⟨hop.isClosed_compl,D.isCompact_boundaryTail_compl hR⟩

theorem isPreconnected_compactifiedTail {R : ℝ} (hR : (∑'j,D.height j)<R) :
    IsPreconnected (D.compactifiedTail R) := by
  let S : Set D.boundary := {z | R<z.val.re}
  let T : Set D.boundary := {z | R<z.val.im}
  have hSP : IsPathConnected S := by
    have h := (D.isPathConnected_rightBoundaryTail (D.total_height_nonneg.trans hR.le)).preimage_coe
      (show D.rightBoundaryTail R⊆D.boundary from inter_subset_left)
    convert h using 1
    ext z
    simp [S,rightBoundaryTail]
  have hTP : IsPathConnected T := by
    have h := (D.isPathConnected_upperBoundaryTail hR).preimage_coe
      (show D.upperBoundaryTail R⊆D.boundary from inter_subset_left)
    convert h using 1
    ext z
    simp [T,upperBoundaryTail]
  have hSimage : (Subtype.val '' S : Set ℂ)=D.rightBoundaryTail R := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.property,hw⟩
    · rintro ⟨hz,hr⟩
      exact ⟨⟨z,hz⟩,hr,rfl⟩
  have hTimage : (Subtype.val '' T : Set ℂ)=D.upperBoundaryTail R := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.property,hw⟩
    · rintro ⟨hz,hr⟩
      exact ⟨⟨z,hz⟩,hr,rfl⟩
  have hInfS : (∞ : OnePoint D.boundary)∈closure (((↑) : D.boundary→OnePoint D.boundary) '' S) := by
    apply D.infty_mem_closure_coe_of_unbounded S
    rw [hSimage]
    exact D.not_isBounded_rightBoundaryTail R
  have hInfT : (∞ : OnePoint D.boundary)∈closure (((↑) : D.boundary→OnePoint D.boundary) '' T) := by
    apply D.infty_mem_closure_coe_of_unbounded T
    rw [hTimage]
    exact D.not_isBounded_upperBoundaryTail hR
  have hS : IsPreconnected (insert (∞ : OnePoint D.boundary) (((↑) : D.boundary→OnePoint D.boundary) '' S)) :=
    (hSP.isConnected.isPreconnected.image _ OnePoint.continuous_coe.continuousOn).subset_closure
      (subset_insert _ _) (insert_subset_iff.mpr ⟨hInfS,subset_closure⟩)
  have hT : IsPreconnected (insert (∞ : OnePoint D.boundary) (((↑) : D.boundary→OnePoint D.boundary) '' T)) :=
    (hTP.isConnected.isPreconnected.image _ OnePoint.continuous_coe.continuousOn).subset_closure
      (subset_insert _ _) (insert_subset_iff.mpr ⟨hInfT,subset_closure⟩)
  have heq : D.compactifiedTail R=
      insert (∞ : OnePoint D.boundary) (((↑) : D.boundary→OnePoint D.boundary) '' S) ∪
      insert (∞ : OnePoint D.boundary) (((↑) : D.boundary→OnePoint D.boundary) '' T) := by
    ext z
    induction z using OnePoint.rec <;> simp [compactifiedTail,boundaryTail,S,T]
  rw [heq]
  exact IsPreconnected.union ∞ (mem_insert _ _) (mem_insert _ _) hS hT

#print axioms infty_mem_closure_coe_of_unbounded
#print axioms isOpen_compactifiedTail
#print axioms isPreconnected_compactifiedTail

end Cantor.InverseSpectral.Comb.Data
