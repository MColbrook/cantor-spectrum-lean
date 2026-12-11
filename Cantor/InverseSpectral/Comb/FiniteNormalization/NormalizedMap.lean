module

public import Cantor.InverseSpectral.Comb.FiniteNormalization.Asymptotic

/-! # Constructed coefficient-one maps for arbitrary finite combs

The positive square-root coefficient derived from the genuine compact
Nevanlinna measure is removed by a positive source dilation. The actual
target comb is preserved exactly. This theorem has no boundary-axis,
normalization, measure-representation, or prevertex hypothesis.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology

variable {J : Type*} [Finite J] (D : Comb.Data J)

theorem exists_finite_normalized_map :
    ∃ F : ℂ → ℂ, ContinuousOn F {z | 0 ≤ z.im} ∧
      DifferentiableOn ℂ F upperHalfPlaneSet ∧ BijOn F upperHalfPlaneSet D.domain ∧
      F 0 = 0 ∧ Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ) ∧
      Tendsto (fun z => F z/z^((1/2:ℝ):ℂ))
        (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1) := by
  obtain ⟨G,hGc,hGd,hGU,hG0,hGinf⟩ := D.exists_origin_infty_map
  obtain ⟨beta,hbeta,hGas⟩ := D.exists_positive_sqrt_coefficient hGc hGd hGU hG0 hGinf
  let a : ℝ := (beta⁻¹)^2
  have ha : 0 < a := sq_pos_of_pos (inv_pos.mpr hbeta)
  have han : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  let A : ℂ → ℂ := fun z => (a:ℂ)*z
  have hAi (z : ℂ) : (A z).im = a*z.im := by simp [A,Complex.mul_im]
  have hAc : Continuous A := continuous_const.mul continuous_id
  have hAd : Differentiable ℂ A := differentiable_id.const_mul (a:ℂ)
  have hAclosed : MapsTo A {z : ℂ | 0 ≤ z.im} {z : ℂ | 0 ≤ z.im} := by
    intro z hz
    change 0 ≤ (A z).im
    rw [hAi]
    exact mul_nonneg ha.le hz
  have hAH : BijOn A upperHalfPlaneSet upperHalfPlaneSet := by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      change 0 < (A z).im
      rw [hAi]
      exact mul_pos ha hz
    · intro z hz w hw heq
      exact mul_left_cancel₀ han heq
    · intro z hz
      refine ⟨(a:ℂ)⁻¹*z,?_,?_⟩
      · change 0 < ((a:ℂ)⁻¹*z).im
        rw [← Complex.ofReal_inv]
        simpa [Complex.mul_im] using mul_pos (inv_pos.mpr ha) (show 0 < z.im from hz)
      · change (a:ℂ)*((a:ℂ)⁻¹*z) = z
        field_simp
  have hAcob : Tendsto A (cobounded ℂ) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa only [A,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] using
      tendsto_norm_cobounded_atTop.const_mul_atTop ha
  have hAinf : Tendsto A (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im})
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) := by
    apply tendsto_inf.mpr
    refine ⟨hAcob.mono_left inf_le_left,tendsto_principal.mpr ?_⟩
    rw [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hAclosed hz)
  have hAHinf : Tendsto A (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet)
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) := by
    apply tendsto_inf.mpr
    refine ⟨hAcob.mono_left inf_le_left,tendsto_principal.mpr ?_⟩
    rw [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hAH.mapsTo hz)
  have hroota : (a:ℂ)^((1/2:ℝ):ℂ) = (beta:ℂ)⁻¹ := by
    rw [← Complex.ofReal_cpow ha.le]
    have hr : a^(1/2:ℝ) = beta⁻¹ := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_sq (inv_nonneg.mpr hbeta.le)
    rw [hr,Complex.ofReal_inv]
  refine ⟨G∘A,hGc.comp hAc.continuousOn hAclosed,hGd.comp hAd.differentiableOn hAH.mapsTo,
    hGU.comp hAH,?_,hGinf.comp hAinf,?_⟩
  · simpa only [Function.comp_apply,A,mul_zero] using hG0
  · have hlim := (hGas.comp hAHinf).mul_const ((beta:ℂ)⁻¹)
    have hbn : (beta:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbeta.ne'
    simp only [mul_inv_cancel₀ hbn] at hlim
    apply hlim.congr'
    change ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet,
      (G (A z)/(A z)^((1/2:ℝ):ℂ))*(beta:ℂ)⁻¹ = (G∘A) z/z^((1/2:ℝ):ℂ)
    exact Eventually.of_forall (fun z => by
      dsimp only [A,Function.comp_apply]
      rw [Complex.ofReal_mul_cpow ha.le,hroota]
      field_simp)

#print axioms exists_finite_normalized_map

end Cantor.InverseSpectral.Comb.Data
