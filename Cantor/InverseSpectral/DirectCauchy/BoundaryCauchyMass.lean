module

public import Cantor.InverseSpectral.DirectCauchy.DenjoyClass
public import Cantor.InverseSpectral.DirectCauchy.CauchyMajorant.CauchyInfinity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The actual complex L1 Cauchy jump mass at planar infinity

This adapts the project CauchyInfinity proof by AI agent
/root/interval_merging from finite positive measures to actual complex
L1 densities. The same literal kernel is uniformly bounded by two on
the unit carrier, so genuine dominated convergence gives the full
complex cobounded limit. The resulting zero jump mass is derived from
the actual Cauchy formula and zF -> 0; it is not an extra moment premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter MeasureTheory Set TauCeti
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem tendsto_mul_cauchy_density_cobounded {K : Set ℝ} (hK : MeasurableSet K)
    (hKsub : K⊆Icc (0 : ℝ) 1) {f : ℝ→ℂ} (hf : IntegrableOn f K) :
    Tendsto (fun z : ℂ=>z*(∫t in K,f t/((t : ℂ)-z))) (cobounded ℂ)
      (𝓝 (-(∫t in K,f t))) := by
  let mu := volume.restrict K
  have hs : ∀ᵐt∂mu,t∈K := ae_restrict_mem hK
  have hF (z : ℂ) : AEStronglyMeasurable (fun t : ℝ=>(z*((t : ℂ)-z)⁻¹)*f t) mu := by
    have hm : Measurable (fun t : ℝ=>z*((t : ℂ)-z)⁻¹) := by fun_prop
    exact hm.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hb : ∀ᶠz in cobounded ℂ,∀ᵐ(t : ℝ)∂mu,
      ‖(z*((t : ℂ)-z)⁻¹)*f t‖≤2*‖f t‖ := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (2 : ℝ)] with z hz
    filter_upwards [hs] with t ht
    have ht01 := hKsub ht
    have ht1 : ‖(t : ℂ)‖≤1 := by
      simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht01.1] using ht01.2
    have hd : ‖z‖/2≤‖(t : ℂ)-z‖ := by
      have hh := norm_le_norm_sub_add z (t : ℂ)
      rw [norm_sub_rev z (t : ℂ)] at hh
      linarith
    have hd0 : 0<‖(t : ℂ)-z‖ := (by linarith : 0<‖z‖/2).trans_le hd
    have hk : ‖z*((t : ℂ)-z)⁻¹‖≤(2 : ℝ) := by
      rw [norm_mul,norm_inv,←div_eq_mul_inv]
      exact (div_le_iff₀ hd0).mpr (by linarith)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
  have hlim (t : ℝ) :
      Tendsto (fun z : ℂ=>(z*((t : ℂ)-z)⁻¹)*f t) (cobounded ℂ) (𝓝 (-f t)) := by
    have hi : Tendsto (fun z : ℂ=>z⁻¹) (cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
    have hd : Tendsto (fun z : ℂ=>(t : ℂ)*z⁻¹-1) (cobounded ℂ) (𝓝 (-1)) := by
      simpa only [mul_zero,zero_sub] using (hi.const_mul (t : ℂ)).sub_const 1
    have hv := hd.inv₀ (by norm_num : (-1 : ℂ)≠0)
    have hkernel : Tendsto (fun z : ℂ=>z*((t : ℂ)-z)⁻¹) (cobounded ℂ) (𝓝 (-1)) := by
      apply (show Tendsto (fun z : ℂ=>((t : ℂ)*z⁻¹-1)⁻¹)
        (cobounded ℂ) (𝓝 (-1)) by simpa only [inv_neg,inv_one] using hv).congr'
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (0 : ℝ)] with z hz
      have hz0 : z≠0 := norm_pos_iff.mp hz
      have heq : (t : ℂ)*z⁻¹-1=((t : ℂ)-z)/z := by field_simp <;> ring
      rw [heq,inv_div,div_eq_mul_inv]
    simpa only [neg_one_mul] using hkernel.mul_const (f t)
  have hi := tendsto_integral_filter_of_dominated_convergence (μ := mu)
    (fun t : ℝ=>2*‖f t‖) (Eventually.of_forall hF) hb (hf.norm.const_mul 2)
      (Eventually.of_forall hlim)
  have heq (z : ℂ) : (∫t,(z*((t : ℂ)-z)⁻¹)*f t∂mu)=z*(∫t,f t/((t : ℂ)-z)∂mu) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t=>by
      change (z*((t : ℂ)-z)⁻¹)*f t=z*(f t/((t : ℂ)-z))
      rw [div_eq_mul_inv]
      ring)
  simpa only [heq,integral_neg] using! hi

theorem tendsto_mul_boundaryCauchyIntegral_cobounded {K : Set ℝ} (hK : MeasurableSet K)
    (hKsub : K⊆Icc (0 : ℝ) 1) {plus minus : ℝ→ℂ}
    (hp : IntegrableOn plus K) (hm : IntegrableOn minus K) :
    Tendsto (fun z : ℂ=>z*boundaryCauchyIntegral K plus minus z) (cobounded ℂ)
      (𝓝 (((2*Real.pi : ℝ) : ℂ)⁻¹*I⁻¹*(-(∫t in K,plus t-minus t)))) := by
  have ht := (tendsto_mul_cauchy_density_cobounded hK hKsub (hp.sub hm)).const_mul
    (((2*Real.pi : ℝ) : ℂ)⁻¹*I⁻¹)
  simp only [Pi.sub_apply] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun z=>by unfold boundaryCauchyIntegral;ring)

theorem integral_boundary_jump_eq_zero_of_cauchy_formula {K : Set ℝ}
    (hK : MeasurableSet K) (hKsub : K⊆Icc (0 : ℝ) 1) {F : ℂ→ℂ}
    {plus minus : ℝ→ℂ} (hp : IntegrableOn plus K) (hm : IntegrableOn minus K)
    (hzero : Tendsto (fun z : ℂ=>z*F z) (cobounded ℂ) (𝓝 0))
    (hformula : EqOn F (boundaryCauchyIntegral K plus minus) (realCarrier K)ᶜ) :
    (∫t in K,plus t-minus t)=0 := by
  have hzero' : Tendsto (fun z : ℂ=>z*boundaryCauchyIntegral K plus minus z)
      (cobounded ℂ) (𝓝 0) := by
    apply hzero.congr'
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (2 : ℝ)] with z hz
    have hzK : z∈(realCarrier K)ᶜ := by
      intro hc
      have heq : z=(z.re : ℂ) := Complex.ext (by simp) (by simpa only [ofReal_im] using hc.1)
      have hn : ‖z‖≤1 := by
        rw [heq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hKsub hc.2).1]
        exact (hKsub hc.2).2
      linarith
    rw [hformula hzK]
  have he := tendsto_nhds_unique (tendsto_mul_boundaryCauchyIntegral_cobounded hK hKsub hp hm) hzero'
  have hc : ((2*Real.pi : ℝ) : ℂ)⁻¹*I⁻¹≠0 :=
    mul_ne_zero (inv_ne_zero (by exact_mod_cast mul_ne_zero (by norm_num : (2 : ℝ)≠0) Real.pi_ne_zero))
      (inv_ne_zero Complex.I_ne_zero)
  exact neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hc)

#print axioms tendsto_mul_cauchy_density_cobounded
#print axioms tendsto_mul_boundaryCauchyIntegral_cobounded
#print axioms integral_boundary_jump_eq_zero_of_cauchy_formula

end Cantor.InverseSpectral.DirectCauchy
