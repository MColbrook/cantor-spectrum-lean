module

public import Cantor.InverseSpectral.Comb.CorrectedTransition.RetainedData
public import Cantor.InverseSpectral.Comb.BoundaryPlateau

/-! # Genuine inverse limits at unique finite boundary fibers

Actual properness makes the image of every closed subset of the closed
source half-plane closed. A unique closed-source boundary fiber then
gives the genuine inverse limit by separation from the image of the
complement of each source ball. This does not assume boundary continuity
of a multivalued slit inverse.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology

theorem isClosed_image_closed_subset {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ))
    {S : Set ℂ} (hS : IsClosed S) (hSsub : S ⊆ {z | 0 ≤ z.im}) : IsClosed (F '' S) := by
  let G : S → ℂ := fun z => F z.val
  have hGc : Continuous G := continuousOn_iff_continuous_restrict.mp (hFc.mono hSsub)
  have hval : Tendsto (fun z : S => z.val) (cocompact S) (cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact]
    exact hS.isClosedEmbedding_subtypeVal.tendsto_cocompact
  have hpr : Tendsto (fun z : S => z.val) (cocompact S) (𝓟 {z : ℂ | 0 ≤ z.im}) :=
    tendsto_principal.mpr (Eventually.of_forall (fun z => hSsub z.property))
  have hGinf : Tendsto G (cocompact S) (cocompact ℂ) :=
    (hFinf.comp (tendsto_inf.mpr ⟨hval,hpr⟩)).mono_right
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

namespace Data

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem tendsto_inverse_of_unique_closed_fiber {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFU : BijOn F upperHalfPlaneSet D.domain)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ))
    {w q : ℂ} (hunique : ∀ z : ℂ, 0 ≤ z.im → F z = w → z = q) :
    Tendsto (invFunOn F upperHalfPlaneSet) (𝓝[D.domain] w) (𝓝 q) := by
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  let S : Set ℂ := {z | 0 ≤ z.im} ∩ (ball q epsilon)ᶜ
  have hS : IsClosed S :=
    (isClosed_le continuous_const Complex.continuous_im).inter isOpen_ball.isClosed_compl
  have hT : IsClosed (F '' S) := isClosed_image_closed_subset hFc hFinf hS inter_subset_left
  have hw : w ∉ F '' S := by
    rintro ⟨z,hz,hzw⟩
    have hzq := hunique z hz.1 hzw
    exact hz.2 (hzq ▸ mem_ball_self hepsilon)
  filter_upwards [nhdsWithin_le_nhds (hT.isOpen_compl.mem_nhds hw),self_mem_nhdsWithin]
    with v hv hvD
  by_contra hn
  have hInv := hFU.surjOn.mapsTo_invFunOn hvD
  have hInvim : 0 ≤ (invFunOn F upperHalfPlaneSet v).im :=
    le_of_lt (show 0 < (invFunOn F upperHalfPlaneSet v).im from hInv)
  apply hv
  refine ⟨invFunOn F upperHalfPlaneSet v,⟨hInvim,?_⟩,invFunOn_eq (hFU.surjOn hvD)⟩
  exact hn

#print axioms tendsto_inverse_of_unique_closed_fiber

end Data

#print axioms isClosed_image_closed_subset

end Cantor.InverseSpectral.Comb
