module

public import Cantor.InverseSpectral.DirectCauchy.GapDivisorIteration.PhaseProduct

/-! # The actual divisor product has zero nontangential phase on the carrier

Its literal logarithm has imaginary part pi times the Poisson extension
of the genuine signed interval datum. Canonical all-aperture Fatou,
and the proved vanishing of that datum on the carrier, force the
normalized product to tend to one. No finite modulus limit is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Set TauCeti
open scoped Topology BigOperators

theorem im_divisorPhaseLog_eq_poisson {c x : ℕ→ℝ}
    (hi : Integrable (divisorPhaseDatum c x) volume) {z : ℂ} (hz : 0<z.im) :
    (divisorPhaseLog c x z).im=Real.pi*
      (upperHalfPlanePoissonIntegralFun (fun t => (divisorPhaseDatum c x t:ℂ)) z).re := by
  have hint := integrable_divisorPhaseLog_integrand hi hz.ne'
  have hpi : Integrable (fun t : ℝ => (divisorPhaseDatum c x t:ℂ))
      upperHalfPlanePoissonMeasure :=
    integrable_upperHalfPlanePoissonMeasure_of_integrable hi.ofReal
  have hk (t : ℝ) : (resolvent (R:=ℝ) z t).im=Real.pi*upperHalfPlanePoissonKernel z t := by
    rw [Complex.im_resolvent_real,upperHalfPlanePoissonKernel_eq]
    have hn : normSq ((t:ℂ)-z)=(t-z.re)^2+z.im^2 := by
      simp only [normSq_apply,sub_re,ofReal_re,sub_im,ofReal_im,zero_sub]
      ring
    rw [hn]
    field_simp [Real.pi_ne_zero]
  calc
    _=∫t : ℝ,((divisorPhaseDatum c x t:ℂ)*((t:ℂ)-z)⁻¹).im :=
      (Complex.imCLM.integral_comp_comm hint).symm
    _=_ := by
      rw [re_upperHalfPlanePoissonIntegralFun hpi,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      rw [Complex.mul_im,ofReal_im,ofReal_re,zero_mul,add_zero,
        ←Complex.resolvent_real_eq_inv,hk]
      ring

theorem ae_divisorPhaseLog_im_upper_nt_zero {K : Set ℝ} (hK : MeasurableSet K)
    {a b c x : ℕ→ℝ} {A B : ℝ}
    (hgap : ∀j,Disjoint K (Ioo (a j) (b j)))
    (hc : ∀j,c j∈Ioo (a j) (b j)) (hx : ∀j,x j∈Icc (a j) (b j))
    (hcBound : ∀j,c j∈Icc A B) (hxBound : ∀j,x j∈Icc A B) :
    ∀ᵐ(t : ℝ)∂volume.restrict K,∀aperture : ℝ,0<aperture →
      Tendsto (fun z : ℂ => (divisorPhaseLog c x z).im)
        (𝓝[upperNontangentialCone t aperture] (t:ℂ)) (𝓝 0) := by
  have hi := integrable_divisorPhaseDatum hcBound hxBound
  have hpi : Integrable (fun t : ℝ => (divisorPhaseDatum c x t:ℂ))
      upperHalfPlanePoissonMeasure :=
    integrable_upperHalfPlanePoissonMeasure_of_integrable hi.ofReal
  filter_upwards [ae_restrict_of_ae
    (ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegralFun hpi),
    ae_restrict_mem hK] with t ht htK
  intro aperture ha
  have htReal := (Complex.continuous_re.continuousAt.tendsto.comp (ht (aperture+1))).const_mul Real.pi
  have htCone := htReal.mono_left (upperCone_filter_le_canonical t aperture)
  have heq : (fun z : ℂ => Real.pi*(upperHalfPlanePoissonIntegralFun
      (fun s => (divisorPhaseDatum c x s:ℂ)) z).re)=ᶠ[𝓝[upperNontangentialCone t aperture] (t:ℂ)]
      (fun z => (divisorPhaseLog c x z).im) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (im_divisorPhaseLog_eq_poisson hi hz.1).symm
  simpa only [Function.comp_def,ofReal_re,divisorPhaseDatum_zero_on_carrier hgap hc hx htK,mul_zero]
    using htCone.congr' heq

theorem exp_div_norm_eq_exp_im (w : ℂ) :
    Complex.exp w/(‖Complex.exp w‖:ℂ)=Complex.exp ((w.im:ℂ)*I) := by
  rw [Complex.norm_exp,Complex.ofReal_exp,div_eq_iff (Complex.exp_ne_zero _),←Complex.exp_add]
  congr 1
  exact ((add_comm ((w.im:ℂ)*I) (w.re:ℂ)).trans (Complex.re_add_im w)).symm

theorem ae_divisor_product_unit_phase_upper_nt {K : Set ℝ} (hK : MeasurableSet K)
    {a b c x : ℕ→ℝ} {A B : ℝ}
    (hgap : ∀j,Disjoint K (Ioo (a j) (b j)))
    (hdisj : Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (hc : ∀j,c j∈Ioo (a j) (b j)) (hx : ∀j,x j∈Icc (a j) (b j))
    (hcBound : ∀j,c j∈Icc A B) (hxBound : ∀j,x j∈Icc A B) :
    ∀ᵐ(t : ℝ)∂volume.restrict K,∀aperture : ℝ,0<aperture →
      Tendsto (fun z : ℂ =>
        (∏'j,(z-(x j:ℂ))/(z-(c j:ℂ)))/
          (‖∏'j,(z-(x j:ℂ))/(z-(c j:ℂ))‖:ℂ))
        (𝓝[upperNontangentialCone t aperture] (t:ℂ)) (𝓝 1) := by
  filter_upwards [ae_divisorPhaseLog_im_upper_nt_zero hK hgap hc hx hcBound hxBound] with t ht
  intro aperture ha
  have hArg := (Complex.continuous_ofReal.continuousAt.tendsto.comp (ht aperture ha)).mul_const I
  have hExp := Complex.continuous_exp.continuousAt.tendsto.comp hArg
  have heq : (fun z : ℂ => Complex.exp (((divisorPhaseLog c x z).im:ℂ)*I))
      =ᶠ[𝓝[upperNontangentialCone t aperture] (t:ℂ)]
      (fun z : ℂ => (∏'j,(z-(x j:ℂ))/(z-(c j:ℂ)))/
        (‖∏'j,(z-(x j:ℂ))/(z-(c j:ℂ))‖:ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [←exp_divisorPhaseLog_eq_product hdisj hc hx hcBound hxBound hz.1,
      exp_div_norm_eq_exp_im]
  simpa only [Function.comp_def,ofReal_zero,zero_mul,Complex.exp_zero] using hExp.congr' heq

#print axioms im_divisorPhaseLog_eq_poisson
#print axioms ae_divisorPhaseLog_im_upper_nt_zero
#print axioms exp_div_norm_eq_exp_im
#print axioms ae_divisor_product_unit_phase_upper_nt

end Cantor.InverseSpectral.DirectCauchy
