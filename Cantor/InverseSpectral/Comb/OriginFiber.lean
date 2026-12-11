module

public import Cantor.InverseSpectral.Comb.OriginApproach
public import Cantor.InverseSpectral.Comb.OriginInfinityMap
public import TauCeti.Analysis.Complex.Conformal.Jordan.Unbounded.BoundaryPrevertex
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-! # The origin fiber of an actual proper comb map is unique

The actual origin approach, not global boundary injectivity, supplies the
pointwise canonical inverse-cluster theorem. This is the boundary datum
needed for uniqueness of two zero/infinity normalized maps.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology BigOperators OnePoint

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem closure_upper_eq_closed_halfplane : closure upperHalfPlaneSet={z : ℂ | 0≤z.im} := by
  apply Subset.antisymm
  · apply closure_minimal ?_ (isClosed_le continuous_const Complex.continuous_im)
    intro z hz
    change 0≤z.im
    exact le_of_lt (show 0<z.im from hz)
  · intro z hz
    by_cases hzi : z.im=0
    · have heq : (z.re:ℂ)=z := Complex.ext rfl (by simpa using hzi.symm)
      rw [←heq]
      exact mem_closure_iff_nhdsWithin_neBot.mpr inferInstance
    · exact subset_closure (lt_of_le_of_ne hz (Ne.symm hzi))

theorem mapsTo_closed_halfplane_closure {F : ℂ→ℂ}
    (hFc : ContinuousOn F {z | 0≤z.im}) (hfU : BijOn F upperHalfPlaneSet D.domain) :
    MapsTo F {z : ℂ | 0≤z.im} (closure D.domain) := by
  have hclosed : ContinuousOn F (closure upperHalfPlaneSet) := by
    rw [closure_upper_eq_closed_halfplane]
    exact hFc
  intro z hz
  have hzcl : z∈closure upperHalfPlaneSet := by rwa [closure_upper_eq_closed_halfplane]
  have hm := hclosed.image_closure ⟨z,hzcl,rfl⟩
  rwa [hfU.image_eq] at hm

theorem origin_fiber_subsingleton {F : ℂ→ℂ}
    (hFc : ContinuousOn F {z | 0≤z.im}) (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hfU : BijOn F upperHalfPlaneSet D.domain)
    (hFinf : Tendsto F (cobounded ℂ⊓𝓟 {z | 0≤z.im}) (cobounded ℂ)) :
    {x : ℝ | F x=0}.Subsingleton := by
  let g : ℂ→ℂ := fun z=>(F z-exteriorPoint)⁻¹
  have hne (z : ℂ) (hz : 0≤z.im) : F z-exteriorPoint≠0 := by
    apply sub_ne_zero.mpr
    intro he
    exact D.exteriorPoint_not_mem_closure (he ▸ D.mapsTo_closed_halfplane_closure hFc hfU hz)
  have hgc : ContinuousOn g {z | 0≤z.im} := (hFc.sub continuousOn_const).inv₀ (fun z hz=>hne z hz)
  have hgd : DifferentiableOn ℂ g upperHalfPlaneSet :=
    (hFd.sub_const exteriorPoint).inv (fun z hz=>hne z (le_of_lt hz))
  have hginf : Tendsto g (cobounded ℂ⊓𝓟 {z | 0≤z.im}) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp ((tendsto_sub_const_cobounded exteriorPoint).comp hFinf)
  have hzeroq : (0:ℂ)≠exteriorPoint := by
    intro he
    have hr := congrArg Complex.re he
    norm_num [exteriorPoint] at hr
  have hsub := subsingleton_inverted_boundary_fiber_of_isPreconnectedApproachAt
    hgc hgd (show EqOn g (fun z=>(F z-exteriorPoint)⁻¹) upperHalfPlaneSet from fun _ _=>rfl)
    hfU hginf (fun h=>D.exteriorPoint_not_mem_closure (subset_closure h)) hzeroq
    D.isPreconnectedApproachAt_origin
  intro x hx y hy
  apply hsub
  · change (F x-exteriorPoint)⁻¹=(0-exteriorPoint)⁻¹
    rw [hx]
  · change (F y-exteriorPoint)⁻¹=(0-exteriorPoint)⁻¹
    rw [hy]

#print axioms mapsTo_closed_halfplane_closure
#print axioms origin_fiber_subsingleton

end Cantor.InverseSpectral.Comb.Data
