module

public import Cantor.InverseSpectral.Comb.InfinityMap

/-! # Constructed comb maps fixing the boundary origin and infinity

A genuine real boundary prevertex of the origin is translated to zero.
The resulting actual map is continuous on the closed half-plane,
conformally bijective in its interior, fixes zero, and tends to infinity.
Its square-root scale has not yet been fixed by this statement.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology BigOperators OnePoint

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem exists_origin_infty_map :
    ∃Θ : ℂ→ℂ,ContinuousOn Θ {z | 0≤z.im} ∧ DifferentiableOn ℂ Θ upperHalfPlaneSet ∧
      BijOn Θ upperHalfPlaneSet D.domain ∧ Θ 0=0 ∧
      Tendsto Θ (cobounded ℂ⊓𝓟 {z | 0≤z.im}) (cobounded ℂ) := by
  obtain ⟨F,hFc,hFd,hFbij,hFinf,t,ht⟩ := D.exists_continuous_upper_map_tendsto_infty
  let A : ℂ→ℂ := fun z=>z+(t:ℂ)
  have hAclosed : MapsTo A {z : ℂ | 0≤z.im} {z : ℂ | 0≤z.im} := by
    intro z hz
    change 0≤(z+(t:ℂ)).im
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using (show 0≤z.im from hz)
  have hAbij : BijOn A upperHalfPlaneSet upperHalfPlaneSet := by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      change 0<(z+(t:ℂ)).im
      simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using (show 0<z.im from hz)
    · intro z hz w hw heq
      exact add_right_cancel heq
    · intro z hz
      refine ⟨z-(t:ℂ),?_,sub_add_cancel _ _⟩
      change 0<(z-(t:ℂ)).im
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using (show 0<z.im from hz)
  have hAc : Continuous A := continuous_id.add continuous_const
  have hAd : DifferentiableOn ℂ A upperHalfPlaneSet := differentiableOn_id.add_const _
  have hAcob : Tendsto A (cobounded ℂ⊓𝓟 {z | 0≤z.im}) (cobounded ℂ) :=
    (tendsto_add_const_cobounded (t:ℂ)).mono_left inf_le_left
  have hApr : Tendsto A (cobounded ℂ⊓𝓟 {z | 0≤z.im}) (𝓟 {z : ℂ | 0≤z.im}) := by
    apply tendsto_principal.mpr
    apply eventually_inf_principal.mpr
    exact Eventually.of_forall (fun z hz=>hAclosed hz)
  have hAinf : Tendsto A (cobounded ℂ⊓𝓟 {z | 0≤z.im})
      (cobounded ℂ⊓𝓟 {z | 0≤z.im}) := by simpa only [inf_idem] using hAcob.inf hApr
  refine ⟨F∘A,hFc.comp hAc.continuousOn hAclosed,hFd.comp hAd hAbij.mapsTo,hFbij.comp hAbij,?_,hFinf.comp hAinf⟩
  simpa only [comp_apply,A,zero_add] using ht

#print axioms exists_origin_infty_map

end Cantor.InverseSpectral.Comb.Data
