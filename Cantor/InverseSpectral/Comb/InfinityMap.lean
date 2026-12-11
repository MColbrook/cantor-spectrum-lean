module

public import Cantor.InverseSpectral.Comb.NoFiniteInfinity

/-! # The actual comb map continuous on the closed half-plane and tending to infinity

The proved unique infinity access removes every finite zero of the
inverted boundary coordinate. Inverting it now gives a genuinely
continuous original map on the whole closed upper half-plane.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology BigOperators OnePoint

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem exists_continuous_upper_map_tendsto_infty :
    ∃F : ℂ→ℂ,ContinuousOn F {z | 0≤z.im} ∧ DifferentiableOn ℂ F upperHalfPlaneSet ∧
      BijOn F upperHalfPlaneSet D.domain ∧
      Tendsto F (cobounded ℂ⊓𝓟 {z | 0≤z.im}) (cobounded ℂ) ∧
      ∃t : ℝ,F t=0 := by
  obtain ⟨f,g,hfd,hfU,hgc,hgd,hgf,hgne,hK,hR,hlim⟩ := D.exists_upper_map_inverted_coordinate
  have hnonzero := D.inverted_coordinate_ne_zero_closed hgc hgd hfU hgf hgne hlim
  let F : ℂ→ℂ := fun z=>exteriorPoint+(g z)⁻¹
  have hFc : ContinuousOn F {z | 0≤z.im} :=
    continuousOn_const.add (hgc.inv₀ (fun z hz=>hnonzero z hz))
  have hEq : EqOn f F upperHalfPlaneSet := by
    intro z hz
    dsimp [F]
    rw [hgf hz,inv_inv]
    ring
  have hFdiff : DifferentiableOn ℂ F upperHalfPlaneSet := hfd.congr hEq.symm
  have hFbij : BijOn F upperHalfPlaneSet D.domain := hfU.congr hEq
  have hne : ∀ᶠ z : ℂ in cobounded ℂ⊓𝓟 {z | 0≤z.im},g z∈({0}:Set ℂ)ᶜ := by
    apply eventually_inf_principal.mpr
    exact Eventually.of_forall (fun z hz=>hnonzero z hz)
  have hGne : Tendsto g (cobounded ℂ⊓𝓟 {z | 0≤z.im}) (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g hlim hne
  have hFinf : Tendsto F (cobounded ℂ⊓𝓟 {z | 0≤z.im}) (cobounded ℂ) :=
    (tendsto_const_add_cobounded exteriorPoint).comp (tendsto_inv₀_nhdsNE_zero.comp hGne)
  have hzeroBoundary : (0:ℂ)∈D.boundary := Or.inl (Or.inl ⟨le_rfl,rfl⟩)
  have hpoint : (0-exteriorPoint)⁻¹∈frontier D.invertedDomain := by
    rw [invertedDomain,frontier_image_inv_sub
      (fun h=>D.exteriorPoint_not_mem_closure (subset_closure h)) D.not_isBounded_domain,D.frontier_domain]
    exact Or.inr ⟨0,hzeroBoundary,rfl⟩
  rw [←hR] at hpoint
  have hpointne : (0-exteriorPoint)⁻¹≠0 := by
    apply inv_ne_zero
    intro he
    have hr := congrArg Complex.re he
    norm_num [exteriorPoint] at hr
  rcases mem_insert_iff.mp hpoint with hp | ⟨z,hzim,hgz⟩
  · exact False.elim (hpointne hp)
  · have hreal : (z.re:ℂ)=z := Complex.ext rfl (by simpa using hzim.symm)
    refine ⟨F,hFc,hFdiff,hFbij,hFinf,z.re,?_⟩
    dsimp [F]
    rw [hreal,hgz,inv_inv]
    ring

#print axioms exists_continuous_upper_map_tendsto_infty

end Cantor.InverseSpectral.Comb.Data
