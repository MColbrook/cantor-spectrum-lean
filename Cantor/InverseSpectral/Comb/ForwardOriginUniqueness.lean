module

public import Cantor.InverseSpectral.Comb.InverseOriginUniqueness

/-! # Actual forward-origin sequences suffice for normalized uniqueness

The unknown map is compared with a known continuous comb map through
its genuine inverse. One actual origin sequence and one actual escaping
sequence identify the two ends of the resulting automorphism. The
unknown inverse-origin limit is derived, then the proved negative-ray
uniqueness theorem applies. No uniform boundary extension of a family
of unknown maps is supplied.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem inverse_origin_of_forward_end_sequences {A G : ℂ → ℂ}
    (hAd : DifferentiableOn ℂ A upperHalfPlaneSet)
    (hAb : BijOn A upperHalfPlaneSet D.domain)
    (hGc : ContinuousOn G {z | 0 ≤ z.im})
    (hGd : DifferentiableOn ℂ G upperHalfPlaneSet)
    (hGb : BijOn G upperHalfPlaneSet D.domain)
    (hGi0 : Tendsto (invFunOn G upperHalfPlaneSet) (𝓝[D.domain] 0) (𝓝 0))
    {a r : ℕ → ℂ} (haH : ∀n, a n ∈ upperHalfPlaneSet)
    (ha : Tendsto a atTop (𝓝 0)) (hAa : Tendsto (A ∘ a) atTop (𝓝 0))
    (hrH : ∀n, r n ∈ upperHalfPlaneSet) (hr : Tendsto r atTop (cobounded ℂ))
    (hAr : Tendsto (A ∘ r) atTop (cobounded ℂ)) :
    Tendsto (invFunOn A upperHalfPlaneSet) (𝓝[D.domain] 0) (𝓝 0) := by
  let P := invFunOn G upperHalfPlaneSet ∘ A
  have hGid : DifferentiableOn ℂ (invFunOn G upperHalfPlaneSet) D.domain := by
    rw [←hGb.image_eq]
    exact hGd.invFunOn isOpen_upperHalfPlaneSet hGb.injOn
  have hPd : DifferentiableOn ℂ P upperHalfPlaneSet := hGid.comp hAd hAb.mapsTo
  have hPb : BijOn P upperHalfPlaneSet upperHalfPlaneSet :=
    (hGb.symm hGb.invOn_invFunOn.symm).comp hAb
  have hAaD : Tendsto (A ∘ a) atTop (𝓝[D.domain] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hAa, Eventually.of_forall (fun n => hAb.mapsTo (haH n))⟩
  have hPa : Tendsto (P ∘ a) atTop (𝓝 0) := hGi0.comp hAaD
  have hArD : Tendsto (A ∘ r) atTop (cobounded ℂ ⊓ 𝓟 D.domain) := by
    apply tendsto_inf.mpr
    refine ⟨hAr, tendsto_principal.mpr ?_⟩
    exact Eventually.of_forall (fun n => hAb.mapsTo (hrH n))
  have hPr : Tendsto (P ∘ r) atTop (cobounded ℂ) :=
    (D.tendsto_invFunOn_cobounded hGc hGb).comp hArD
  obtain ⟨l, hl, hP⟩ := exists_positive_dilation_of_automorphism_end_sequences
    hPd hPb haH hrH ha hPa hr hPr
  have hEq : EqOn A (fun z => G (z * (l : ℂ))) upperHalfPlaneSet := by
    intro z hz
    have h := hGb.surjOn.rightInvOn_invFunOn (hAb.mapsTo hz)
    change G (P z) = A z at h
    rw [hP hz] at h
    exact h.symm
  have hln : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have hlim := hGi0.div_const (l : ℂ)
  simp only [zero_div] at hlim
  apply hlim.congr'
  apply eventually_nhdsWithin_of_forall
  intro w hw
  let v := invFunOn G upperHalfPlaneSet w
  have hv : v ∈ upperHalfPlaneSet := hGb.surjOn.mapsTo_invFunOn hw
  have hz : v / (l : ℂ) ∈ upperHalfPlaneSet := by
    change 0 < (v / (l : ℂ)).im
    simpa only [Complex.div_ofReal_im] using div_pos hv hl
  have hAz : A (v / (l : ℂ)) = w := by
    rw [hEq hz]
    change G ((v / (l : ℂ)) * (l : ℂ)) = w
    rw [div_mul_cancel₀ _ hln]
    exact hGb.surjOn.rightInvOn_invFunOn hw
  have hinv := hAb.injOn.leftInvOn_invFunOn hz
  rw [hAz] at hinv
  exact hinv.symm

theorem negative_normalized_eqOn_of_forward_end_sequences {A G : ℂ → ℂ} {B : ℝ → ℂ}
    (hAd : DifferentiableOn ℂ A upperHalfPlaneSet)
    (hAb : BijOn A upperHalfPlaneSet D.domain)
    (hGc : ContinuousOn G {z | 0 ≤ z.im})
    (hGd : DifferentiableOn ℂ G upperHalfPlaneSet)
    (hGb : BijOn G upperHalfPlaneSet D.domain) (hG0 : G 0 = 0)
    (hGi0 : Tendsto (invFunOn G upperHalfPlaneSet) (𝓝[D.domain] 0) (𝓝 0))
    {a r : ℕ → ℂ} (haH : ∀n, a n ∈ upperHalfPlaneSet)
    (ha : Tendsto a atTop (𝓝 0)) (hAa : Tendsto (A ∘ a) atTop (𝓝 0))
    (hrH : ∀n, r n ∈ upperHalfPlaneSet) (hr : Tendsto r atTop (cobounded ℂ))
    (hAr : Tendsto (A ∘ r) atTop (cobounded ℂ))
    (hAneg : ∀y : ℝ, 0 < y →
      Tendsto A (𝓝[upperHalfPlaneSet] (((-(y^2) : ℝ) : ℂ))) (𝓝 (B y)))
    (hAas : Tendsto (fun y : ℝ => B y / ((y : ℂ) * I)) atTop (𝓝 1))
    (hGas : Tendsto (fun y : ℝ => G (((-(y^2) : ℝ) : ℂ)) / ((y : ℂ) * I))
      atTop (𝓝 1)) : EqOn A G upperHalfPlaneSet := by
  have hAi0 := D.inverse_origin_of_forward_end_sequences
    hAd hAb hGc hGd hGb hGi0 haH ha hAa hrH hr hAr
  exact D.negative_normalized_eqOn_of_inverse_origin
    hAd hAb hAi0 hGc hGd hGb hG0 hrH hr hAr hAneg hAas hGas

#print axioms inverse_origin_of_forward_end_sequences
#print axioms negative_normalized_eqOn_of_forward_end_sequences

end Cantor.InverseSpectral.Comb.Data
