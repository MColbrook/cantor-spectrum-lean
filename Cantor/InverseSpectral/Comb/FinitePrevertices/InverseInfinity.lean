module

public import Cantor.InverseSpectral.Comb.FinitePrevertices.BoundarySurjective
public import Cantor.InverseSpectral.Comb.NormalizedUniqueness
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-! # Actual inverse maps at infinity

A continuous map on the closed half-plane is bounded on each bounded
closed half-ball. Any actual inverse branch whose image tends to
infinity must therefore tend to infinity itself. This elementary
compactness argument gives the genuine squared asymptotic of the
conformal inverse, with no inverse-normalization premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology

theorem tendsto_cobounded_of_continuousOn_factor {X : Type*} {l : Filter X}
    {F : ℂ → ℂ} {G W : X → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hG : ∀ᶠ x in l, 0 ≤ (G x).im)
    (hEq : ∀ᶠ x in l, F (G x) = W x)
    (hW : Tendsto W l (cobounded ℂ)) : Tendsto G l (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  apply Filter.tendsto_atTop.mpr
  intro R
  let K : Set ℂ := closedBall 0 (max R 0) ∩ {z | 0 ≤ z.im}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hFc.mono inter_subset_right)
  filter_upwards [hG,hEq,(tendsto_norm_cobounded_atTop.comp hW).eventually_gt_atTop B]
    with x hx hxeq hxB
  by_contra hn
  have hxR : ‖G x‖ ≤ max R 0 := (le_of_not_ge hn).trans (le_max_left _ _)
  have hm : G x ∈ K := ⟨by simpa only [mem_closedBall,dist_zero_right] using hxR,hx⟩
  have hb := hB (G x) hm
  rw [hxeq] at hb
  exact hxB.not_ge hb

namespace Data

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem tendsto_invFunOn_cobounded {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFU : BijOn F upperHalfPlaneSet D.domain) :
    Tendsto (invFunOn F upperHalfPlaneSet) (cobounded ℂ ⊓ 𝓟 D.domain) (cobounded ℂ) := by
  apply tendsto_cobounded_of_continuousOn_factor hFc
  · rw [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => (hFU.surjOn.mapsTo_invFunOn hz).le)
  · rw [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => invFunOn_eq (hFU.surjOn hz))
  · exact tendsto_id.mono_left inf_le_left

theorem tendsto_invFunOn_div_sq {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFU : BijOn F upperHalfPlaneSet D.domain)
    (hFas : Tendsto (fun z => F z/z^((1/2:ℝ):ℂ))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1)) :
    Tendsto (fun w => invFunOn F upperHalfPlaneSet w/w^2)
      (cobounded ℂ ⊓ 𝓟 D.domain) (𝓝 1) := by
  have harg : Tendsto (invFunOn F upperHalfPlaneSet) (cobounded ℂ ⊓ 𝓟 D.domain)
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) := by
    apply tendsto_inf.mpr
    refine ⟨D.tendsto_invFunOn_cobounded hFc hFU,tendsto_principal.mpr ?_⟩
    rw [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hFU.surjOn.mapsTo_invFunOn hz)
  have hlim := ((tendsto_square_ratio_of_sqrt_ratio hFas).comp harg).inv₀ one_ne_zero
  simp only [inv_one] at hlim
  apply hlim.congr'
  change ∀ᶠ w in cobounded ℂ ⊓ 𝓟 D.domain,
    (F (invFunOn F upperHalfPlaneSet w)^2/invFunOn F upperHalfPlaneSet w)⁻¹ =
      invFunOn F upperHalfPlaneSet w/w^2
  rw [eventually_inf_principal]
  exact Eventually.of_forall (fun w hw => by
    rw [invFunOn_eq (hFU.surjOn hw),inv_div])

#print axioms tendsto_invFunOn_cobounded
#print axioms tendsto_invFunOn_div_sq

end Data

#print axioms tendsto_cobounded_of_continuousOn_factor

end Cantor.InverseSpectral.Comb
