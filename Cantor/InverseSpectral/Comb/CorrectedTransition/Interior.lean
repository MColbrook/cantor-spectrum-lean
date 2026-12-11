module

public import Cantor.InverseSpectral.Comb.FinitePrevertices.InverseInfinity
public import Cantor.InverseSpectral.Comb.PickLinearCoefficient

/-! # The actual interior corrected-comb transition

The transition is the genuine conformal inverse of the larger comb map
composed with the original map. Its holomorphy, half-plane range,
normalization and imaginary-part expansion are derived from the actual
maps and domain inclusion, rather than supplied as transition axioms.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology

def conformalTransition (G F : ℂ → ℂ) : ℂ → ℂ :=
  invFunOn G upperHalfPlaneSet ∘ F

namespace Data

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem conformalTransition_mapsTo {F G : ℂ → ℂ}
    (hGU : BijOn G upperHalfPlaneSet D.domain)
    (hFmap : MapsTo F upperHalfPlaneSet D.domain) :
    MapsTo (conformalTransition G F) upperHalfPlaneSet upperHalfPlaneSet :=
  hGU.surjOn.mapsTo_invFunOn.comp hFmap

theorem conformalTransition_equation {F G : ℂ → ℂ}
    (hGU : BijOn G upperHalfPlaneSet D.domain)
    (hFmap : MapsTo F upperHalfPlaneSet D.domain) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    G (conformalTransition G F z) = F z := invFunOn_eq (hGU.surjOn (hFmap hz))

theorem differentiableOn_conformalTransition {F G : ℂ → ℂ}
    (hGd : DifferentiableOn ℂ G upperHalfPlaneSet)
    (hGU : BijOn G upperHalfPlaneSet D.domain)
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFmap : MapsTo F upperHalfPlaneSet D.domain) :
    DifferentiableOn ℂ (conformalTransition G F) upperHalfPlaneSet := by
  have hi : DifferentiableOn ℂ (invFunOn G upperHalfPlaneSet) D.domain := by
    rw [← hGU.image_eq]
    exact hGd.invFunOn isOpen_upperHalfPlaneSet hGU.injOn
  exact hi.comp hFd hFmap

theorem tendsto_conformalTransition_div {F G : ℂ → ℂ}
    (hGc : ContinuousOn G {z | 0 ≤ z.im})
    (hGU : BijOn G upperHalfPlaneSet D.domain)
    (hGas : Tendsto (fun z => G z/z^((1/2:ℝ):ℂ))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1))
    (hFmap : MapsTo F upperHalfPlaneSet D.domain)
    (hFas : Tendsto (fun z => F z/z^((1/2:ℝ):ℂ))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1)) :
    Tendsto (fun z => conformalTransition G F z/z)
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1) := by
  have hFcb := Cantor.Operators.tendsto_cobounded_of_squareRoot_asymptotic hFas
  have harg : Tendsto F (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet)
      (cobounded ℂ ⊓ 𝓟 D.domain) := by
    apply tendsto_inf.mpr
    refine ⟨hFcb,tendsto_principal.mpr ?_⟩
    rw [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hFmap hz)
  have hlim := ((D.tendsto_invFunOn_div_sq hGc hGU hGas).comp harg).mul
    (Data.tendsto_square_ratio_of_sqrt_ratio hFas)
  simp only [mul_one] at hlim
  apply hlim.congr'
  change ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet,
    (invFunOn G upperHalfPlaneSet (F z)/(F z)^2)*((F z)^2/z) = conformalTransition G F z/z
  rw [eventually_inf_principal]
  exact Eventually.of_forall (fun z hz => by
    have hn : F z ≠ 0 := fun heq => by simpa [heq] using (hFmap hz).2.1
    dsimp only [conformalTransition,Function.comp_apply]
    field_simp)

theorem conformalTransition_im_ge {F G : ℂ → ℂ}
    (hGc : ContinuousOn G {z | 0 ≤ z.im})
    (hGd : DifferentiableOn ℂ G upperHalfPlaneSet)
    (hGU : BijOn G upperHalfPlaneSet D.domain)
    (hGas : Tendsto (fun z => G z/z^((1/2:ℝ):ℂ))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1))
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFmap : MapsTo F upperHalfPlaneSet D.domain)
    (hFas : Tendsto (fun z => F z/z^((1/2:ℝ):ℂ))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1)) :
    ∀ z ∈ upperHalfPlaneSet, z.im ≤ (conformalTransition G F z).im :=
  pick_im_ge_im_of_normalization
    (D.differentiableOn_conformalTransition hGd hGU hFd hFmap)
    (fun z hz => (D.conformalTransition_mapsTo hGU hFmap hz).le)
    (D.tendsto_conformalTransition_div hGc hGU hGas hFmap hFas)

#print axioms conformalTransition_mapsTo
#print axioms conformalTransition_equation
#print axioms differentiableOn_conformalTransition
#print axioms tendsto_conformalTransition_div
#print axioms conformalTransition_im_ge

end Data

end Cantor.InverseSpectral.Comb
