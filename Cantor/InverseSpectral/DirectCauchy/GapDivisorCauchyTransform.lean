module

public import Cantor.InverseSpectral.Comb.GapResolvent
public import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # A genuine probability Cauchy transform under one gap-divisor factor

The zero at the reference point fixes the actual total mass. The node
and reference lie in the same charge-free gap, so the actual density is
nonnegative almost everywhere. Genuine change of measure and partial
fractions prove the literal Cauchy transform identity. No Herglotz or
probability conclusion is postulated.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Metric Set TauCeti
open Cantor.InverseSpectral.Comb
open scoped Topology ENNReal

def gapDivisorWeight (c x t : ℝ) : ℝ := (t-x)/(t-c)

def gapDivisorMeasure (mu : Measure ℝ) (c x : ℝ) : Measure ℝ :=
  mu.withDensity (fun t => ENNReal.ofReal (gapDivisorWeight c x t))

theorem gapDivisorWeight_nonneg_ae {mu : Measure ℝ} {a b c x : ℝ}
    (hnull : mu (Ioo a b)=0) (hc : c∈Ioo a b) (hx : x∈Icc a b) :
    ∀ᵐt ∂mu,0≤gapDivisorWeight c x t := by
  have hout : ∀ᵐt ∂mu,t∉Ioo a b := by
    simpa only [ae_iff,not_not,Set.setOf_mem_eq] using! hnull
  filter_upwards [hout] with t ht
  change 0≤(t-x)/(t-c)
  have hsplit : t≤a ∨ b≤t := by simpa only [mem_Ioo,not_and_or,not_lt] using ht
  rcases hsplit with ht|ht
  · exact div_nonneg_of_nonpos (by linarith [hx.1]) (by linarith [hc.1])
  · exact div_nonneg (by linarith [hx.2]) (by linarith [hc.2])

theorem integrable_gapDivisorWeight {mu : Measure ℝ} [IsFiniteMeasure mu] {a b c x : ℝ}
    (hnull : mu (Ioo a b)=0) (hc : c∈Ioo a b) :
    Integrable (gapDivisorWeight c x) mu := by
  have hcs := not_mem_support_of_null_gap hnull hc
  have hci := complex_not_mem_image_support hcs
  have hi := integrable_resolvent (μ:=mu) hci
  have hreal : Integrable (fun t : ℝ => (t-c)⁻¹) mu := by
    simpa only [RCLike.re_eq_complex_re,resolvent_real_boundary,Complex.ofReal_re] using! hi.re
  have heq : gapDivisorWeight c x=ᵐ[mu](fun t : ℝ => 1+(c-x)*(t-c)⁻¹) := by
    filter_upwards [Measure.support_mem_ae] with t ht
    have htc : t≠c := fun heq => hcs (heq ▸ ht)
    dsimp only [gapDivisorWeight]
    field_simp [sub_ne_zero.mpr htc]
    <;> ring
  exact ((integrable_const (1:ℝ)).add (hreal.const_mul (c-x))).congr heq.symm

theorem integral_gapDivisorWeight_eq_one {mu : Measure ℝ} [IsProbabilityMeasure mu]
    {a b c x : ℝ} (hnull : mu (Ioo a b)=0) (hc : c∈Ioo a b)
    (hzero : resolventTransform mu (c:ℂ)=0) :
    (∫t,gapDivisorWeight c x t∂mu)=1 := by
  have hcs := not_mem_support_of_null_gap hnull hc
  have hci := complex_not_mem_image_support hcs
  have hi := integrable_resolvent (μ:=mu) hci
  have hreal : Integrable (fun t : ℝ => (t-c)⁻¹) mu := by
    simpa only [RCLike.re_eq_complex_re,resolvent_real_boundary,Complex.ofReal_re] using! hi.re
  have hmap : (resolventTransform mu (c:ℂ)).re=(∫t : ℝ,(t-c)⁻¹∂mu) := by
    rw [resolventTransform_apply]
    simpa only [Complex.reCLM_apply,Function.comp_def,resolvent_real_boundary,Complex.ofReal_re]
      using! (Complex.reCLM.integral_comp_comm hi).symm
  have hmean : (∫t : ℝ,(t-c)⁻¹∂mu)=0 := by rw [←hmap,hzero,zero_re]
  have heq : gapDivisorWeight c x=ᵐ[mu](fun t : ℝ => 1+(c-x)*(t-c)⁻¹) := by
    filter_upwards [Measure.support_mem_ae] with t ht
    have htc : t≠c := fun heq => hcs (heq ▸ ht)
    dsimp only [gapDivisorWeight]
    field_simp [sub_ne_zero.mpr htc]
    <;> ring
  rw [integral_congr_ae heq,integral_add (integrable_const (1:ℝ)) (hreal.const_mul (c-x)),
    integral_const_mul,hmean]
  simp

theorem gapDivisorMeasure_isProbability {mu : Measure ℝ} [IsProbabilityMeasure mu]
    {a b c x : ℝ} (hnull : mu (Ioo a b)=0) (hc : c∈Ioo a b) (hx : x∈Icc a b)
    (hzero : resolventTransform mu (c:ℂ)=0) : IsProbabilityMeasure (gapDivisorMeasure mu c x) := by
  constructor
  rw [gapDivisorMeasure,withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [←ofReal_integral_eq_lintegral_ofReal (integrable_gapDivisorWeight hnull hc)
    (gapDivisorWeight_nonneg_ae hnull hc hx),integral_gapDivisorWeight_eq_one hnull hc hzero]
  norm_num

theorem resolventTransform_gapDivisorMeasure {mu : Measure ℝ} [IsFiniteMeasure mu]
    {a b c x : ℝ} (hnull : mu (Ioo a b)=0) (hc : c∈Ioo a b) (hx : x∈Icc a b)
    (hzero : resolventTransform mu (c:ℂ)=0) {z : ℂ}
    (hz : z∉algebraMap ℝ ℂ '' mu.support) (hzc : z≠(c:ℂ)) :
    resolventTransform (gapDivisorMeasure mu c x) z=
      ((z-(x:ℂ))/(z-(c:ℂ)))*resolventTransform mu z := by
  have hcs := not_mem_support_of_null_gap hnull hc
  have hci := complex_not_mem_image_support hcs
  have hiz := integrable_resolvent (μ:=mu) hz
  have hic := integrable_resolvent (μ:=mu) hci
  have hwm : Measurable (gapDivisorWeight c x) := by unfold gapDivisorWeight;fun_prop
  let A : ℂ := (z-(x:ℂ))/(z-(c:ℂ))
  let B : ℂ := ((x:ℂ)-(c:ℂ))/(z-(c:ℂ))
  rw [resolventTransform_apply,gapDivisorMeasure,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hwm.aemeasurable (gapDivisorWeight_nonneg_ae hnull hc hx)]
  have heq : (fun t : ℝ => gapDivisorWeight c x t • resolvent (R:=ℝ) z t)=ᵐ[mu]
      (fun t : ℝ => A*resolvent (R:=ℝ) z t+B*resolvent (R:=ℝ) (c:ℂ) t) := by
    filter_upwards [Measure.support_mem_ae] with t ht
    have htc : t≠c := fun heq => hcs (heq ▸ ht)
    have htcC : (t:ℂ)-(c:ℂ)≠0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne htc)
    have htz : (t:ℂ)-z≠0 := by
      intro heq
      exact hz ⟨t,ht,sub_eq_zero.mp heq⟩
    simp only [Complex.real_smul,Complex.resolvent_real_eq_inv,gapDivisorWeight,
      Complex.ofReal_div,Complex.ofReal_sub]
    dsimp only [A,B]
    field_simp [htcC,htz,sub_ne_zero.mpr hzc]
    <;> ring
  rw [integral_congr_ae heq,integral_add (hiz.const_mul A) (hic.const_mul B),
    integral_const_mul,integral_const_mul,←resolventTransform_apply,←resolventTransform_apply,hzero,
    mul_zero,add_zero]

theorem exists_probability_gap_divisor_transform {mu : Measure ℝ} [IsProbabilityMeasure mu]
    {a b c x : ℝ} (hnull : mu (Ioo a b)=0) (hc : c∈Ioo a b) (hx : x∈Icc a b)
    (hzero : resolventTransform mu (c:ℂ)=0) :
    ∃nu : Measure ℝ,IsProbabilityMeasure nu ∧ nu≪mu ∧
      ∀z : ℂ,z∉algebraMap ℝ ℂ '' mu.support → z≠(c:ℂ) →
        resolventTransform nu z=((z-(x:ℂ))/(z-(c:ℂ)))*resolventTransform mu z :=
  ⟨gapDivisorMeasure mu c x,gapDivisorMeasure_isProbability hnull hc hx hzero,
    withDensity_absolutelyContinuous mu _,fun z hz hzc => resolventTransform_gapDivisorMeasure hnull hc hx hzero hz hzc⟩

#print axioms gapDivisorWeight_nonneg_ae
#print axioms integrable_gapDivisorWeight
#print axioms integral_gapDivisorWeight_eq_one
#print axioms gapDivisorMeasure_isProbability
#print axioms resolventTransform_gapDivisorMeasure
#print axioms exists_probability_gap_divisor_transform

end Cantor.InverseSpectral.DirectCauchy
