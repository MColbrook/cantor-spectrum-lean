module

public import Cantor.InverseSpectral.Comb.FiniteNormalization.NormalizedMap
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Actual boundary surjectivity of proper comb maps

Properness at infinity and continuity on the closed half-plane make its
restricted map proper and hence closed. Its real boundary therefore
covers the entire actual comb frontier. Boundary injectivity is neither
needed nor asserted.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem isClosed_image_closed_halfplane {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ)) :
    IsClosed (F '' {z : ℂ | 0 ≤ z.im}) := by
  let S : Set ℂ := {z | 0 ≤ z.im}
  have hS : IsClosed S := isClosed_le continuous_const Complex.continuous_im
  let G : S → ℂ := fun z => F z.val
  have hGc : Continuous G := continuousOn_iff_continuous_restrict.mp hFc
  have hval : Tendsto (fun z : S => z.val) (cocompact S) (cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact]
    exact hS.isClosedEmbedding_subtypeVal.tendsto_cocompact
  have hpr : Tendsto (fun z : S => z.val) (cocompact S) (𝓟 S) :=
    tendsto_principal.mpr (Eventually.of_forall (fun z => z.property))
  have hGinf : Tendsto G (cocompact S) (cocompact ℂ) := by
    exact (hFinf.comp (tendsto_inf.mpr ⟨hval,hpr⟩)).mono_right
      (show cobounded ℂ ≤ cocompact ℂ from Metric.cobounded_eq_cocompact.le)
  have hproper : IsProperMap G := isProperMap_iff_tendsto_cocompact.mpr ⟨hGc,hGinf⟩
  have hclosed : IsClosed (G '' univ) := hproper.isClosedMap univ isClosed_univ
  convert hclosed using 1
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,mem_univ _,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z.val,z.property,rfl⟩

theorem exists_real_boundary_preimage {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFU : BijOn F upperHalfPlaneSet D.domain)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ))
    {w : ℂ} (hw : w ∈ D.boundary) : ∃ x : ℝ, F (x:ℂ) = w := by
  have hwcl : w ∈ closure D.domain := by
    apply frontier_subset_closure
    rwa [D.frontier_domain]
  have hsub : D.domain ⊆ F '' {z : ℂ | 0 ≤ z.im} := by
    intro z hz
    obtain ⟨v,hv,hvz⟩ := hFU.surjOn hz
    exact ⟨v,le_of_lt (show 0 < v.im from hv),hvz⟩
  have himg := closure_minimal hsub (isClosed_image_closed_halfplane hFc hFinf) hwcl
  obtain ⟨z,hz,hzw⟩ := himg
  have hzi : z.im = 0 := by
    by_contra hn
    have hzpos : 0 < z.im := lt_of_le_of_ne hz (Ne.symm hn)
    have hwD : w ∈ D.domain := hzw ▸ hFU.mapsTo hzpos
    have hwfront : w ∈ frontier D.domain := by rwa [D.frontier_domain]
    exact (D.isOpen_domain.frontier_eq.subset hwfront).2 hwD
  refine ⟨z.re,?_⟩
  have heq : (z.re:ℂ) = z := Complex.ext rfl (by simpa using hzi.symm)
  rwa [heq]

#print axioms isClosed_image_closed_halfplane
#print axioms exists_real_boundary_preimage

end Cantor.InverseSpectral.Comb.Data
