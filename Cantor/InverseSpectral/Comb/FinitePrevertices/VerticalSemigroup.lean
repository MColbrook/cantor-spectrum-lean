module

public import Cantor.InverseSpectral.Comb.FinitePrevertices.InverseInfinity

/-! # The genuine vertical-translation semigroup of a comb

The actual comb is invariant under upward translation. Conjugating this
translation by the actual conformal bijection constructs holomorphic
half-plane self-maps. Their coefficient-one asymptotic and their time
derivative are proved from the original map and its genuine inverse.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open scoped Topology

def verticalTransition (F : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  invFunOn F upperHalfPlaneSet (F z+(t:ℂ)*I)

theorem tendsto_shift_sq_div {F : ℂ → ℂ}
    (hFas : Tendsto (fun z => F z/z^((1/2:ℝ):ℂ))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1)) (c : ℂ) :
    Tendsto (fun z => (F z+c)^2/z) (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1) := by
  have hFcb := Cantor.Operators.tendsto_cobounded_of_squareRoot_asymptotic hFas
  have hinv := tendsto_inv₀_cobounded.comp hFcb
  have hfactor := (hinv.const_mul c).const_add 1
  simp only [mul_zero,add_zero] at hfactor
  have hlim := (Data.tendsto_square_ratio_of_sqrt_ratio hFas).mul (hfactor.pow 2)
  simp only [one_pow,mul_one] at hlim
  apply hlim.congr'
  filter_upwards [(tendsto_norm_cobounded_atTop.comp hFcb).eventually_gt_atTop 0] with z hz
  have hne : F z ≠ 0 := norm_pos_iff.mp hz
  change (F z^2/z)*(1+c*(F z)⁻¹)^2 = (F z+c)^2/z
  field_simp

namespace Data

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem add_nonneg_im_mem_domain {w : ℂ} (hw : w ∈ D.domain) {t : ℝ} (ht : 0 ≤ t) :
    w+(t:ℂ)*I ∈ D.domain := by
  apply D.mem_of_re_eq_of_im_ge hw
  · simp
  · simpa only [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re] using le_add_of_nonneg_right ht

theorem verticalTransition_mem_upper {F : ℂ → ℂ}
    (hFU : BijOn F upperHalfPlaneSet D.domain) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : verticalTransition F t z ∈ upperHalfPlaneSet :=
  hFU.surjOn.mapsTo_invFunOn (D.add_nonneg_im_mem_domain (hFU.mapsTo hz) ht)

theorem verticalTransition_equation {F : ℂ → ℂ}
    (hFU : BijOn F upperHalfPlaneSet D.domain) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : F (verticalTransition F t z) = F z+(t:ℂ)*I :=
  invFunOn_eq (hFU.surjOn (D.add_nonneg_im_mem_domain (hFU.mapsTo hz) ht))

theorem verticalTransition_zero {F : ℂ → ℂ}
    (hFU : BijOn F upperHalfPlaneSet D.domain) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    verticalTransition F 0 z = z := by
  simpa only [verticalTransition,Complex.ofReal_zero,zero_mul,add_zero] using
    hFU.injOn.leftInvOn_invFunOn hz

theorem differentiableOn_verticalTransition {F : ℂ → ℂ}
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) {t : ℝ} (ht : 0 ≤ t) :
    DifferentiableOn ℂ (verticalTransition F t) upperHalfPlaneSet := by
  have hi : DifferentiableOn ℂ (invFunOn F upperHalfPlaneSet) D.domain := by
    rw [← hFU.image_eq]
    exact hFd.invFunOn isOpen_upperHalfPlaneSet hFU.injOn
  exact hi.comp (hFd.add_const _) (fun z hz => D.add_nonneg_im_mem_domain (hFU.mapsTo hz) ht)

theorem tendsto_verticalTransition_div {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFU : BijOn F upperHalfPlaneSet D.domain)
    (hFas : Tendsto (fun z => F z/z^((1/2:ℝ):ℂ))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun z => verticalTransition F t z/z)
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1) := by
  have hFcb := Cantor.Operators.tendsto_cobounded_of_squareRoot_asymptotic hFas
  have hWcb := (tendsto_add_const_cobounded ((t:ℂ)*I)).comp hFcb
  have hW : Tendsto (fun z => F z+(t:ℂ)*I)
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (cobounded ℂ ⊓ 𝓟 D.domain) := by
    apply tendsto_inf.mpr
    refine ⟨hWcb,tendsto_principal.mpr ?_⟩
    rw [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => D.add_nonneg_im_mem_domain (hFU.mapsTo hz) ht)
  have hlim := ((D.tendsto_invFunOn_div_sq hFc hFU hFas).comp hW).mul
    (tendsto_shift_sq_div hFas ((t:ℂ)*I))
  simp only [mul_one] at hlim
  apply hlim.congr'
  change ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet,
    (invFunOn F upperHalfPlaneSet (F z+(t:ℂ)*I)/(F z+(t:ℂ)*I)^2)*
      ((F z+(t:ℂ)*I)^2/z) = verticalTransition F t z/z
  rw [eventually_inf_principal]
  exact Eventually.of_forall (fun z hz => by
    have hWz := D.add_nonneg_im_mem_domain (hFU.mapsTo hz) ht
    have hn : F z+(t:ℂ)*I ≠ 0 := fun heq => by simpa [heq] using hWz.2.1
    dsimp only [verticalTransition]
    field_simp)

theorem hasDerivAt_verticalTransition_time_im {F : ℂ → ℂ}
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    HasDerivAt (fun t : ℝ => (verticalTransition F t z).im) ((deriv F z)⁻¹).re 0 := by
  have hi := hasDerivAt_invFunOn hFd isOpen_upperHalfPlaneSet hFU.injOn hz
  have harg : HasDerivAt (fun t : ℝ => F z+(t:ℂ)*I) I 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).ofReal_comp.mul_const I).const_add (F z))
  have hi' : HasDerivAt (invFunOn F upperHalfPlaneSet) (deriv F z)⁻¹
      (F z+(0:ℂ)*I) := by simpa using hi
  have hc := HasDerivAt.scomp (0:ℝ) hi' harg
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hc
  simpa only [verticalTransition,Function.comp_def,smul_eq_mul,Complex.imCLM_apply,
    Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,one_mul,zero_add] using! him

#print axioms add_nonneg_im_mem_domain
#print axioms verticalTransition_mem_upper
#print axioms verticalTransition_equation
#print axioms verticalTransition_zero
#print axioms differentiableOn_verticalTransition
#print axioms tendsto_verticalTransition_div
#print axioms hasDerivAt_verticalTransition_time_im

end Data

#print axioms tendsto_shift_sq_div

end Cantor.InverseSpectral.Comb
