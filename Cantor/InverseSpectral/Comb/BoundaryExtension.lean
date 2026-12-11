module

public import Cantor.InverseSpectral.Comb.InvertedBoundary
public import Cantor.InverseSpectral.Comb.RiemannMaps
public import TauCeti.Analysis.Complex.Conformal.Jordan.Unbounded.LocallyConnectedBoundary

/-! # Constructed actual boundary extensions for the countable comb

The proved actual inverted frontier is locally connected. Canonical
Caratheodory therefore constructs a continuous closed-disk extension and
an upper-half-plane map with continuous inverted boundary coordinate.
Only the interior is asserted injective; slit sides can share a boundary
value.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter TauCeti
open scoped Topology BigOperators OnePoint

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem exists_upper_map_inverted_coordinate :
    ∃ f g : ℂ→ℂ,DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧
      BijOn f UpperHalfPlane.upperHalfPlaneSet D.domain ∧
      ContinuousOn g {z | 0≤z.im} ∧ DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet ∧
      EqOn g (fun z=>(f z-exteriorPoint)⁻¹) UpperHalfPlane.upperHalfPlaneSet ∧
      (∀z∈UpperHalfPlane.upperHalfPlaneSet,g z≠0) ∧
      insert 0 (g '' {z | 0≤z.im})=closure D.invertedDomain ∧
      insert 0 (g '' {z | z.im=0})=frontier D.invertedDomain ∧
      Tendsto g (cobounded ℂ⊓𝓟 {z | 0≤z.im}) (𝓝 0) := by
  letI : LocallyConnectedSpace (frontier ((fun z : ℂ=>(z-exteriorPoint)⁻¹) '' D.domain)) :=
    D.locallyConnected_inverted_frontier
  exact exists_bijOn_upperHalfPlaneSet_of_locallyConnectedSpace_frontier_image_inv_sub
    D.isOpen_domain D.isSimplyConnected_domain D.exteriorPoint_not_mem_closure D.not_isBounded_domain

#print axioms exists_upper_map_inverted_coordinate

end Cantor.InverseSpectral.Comb.Data
