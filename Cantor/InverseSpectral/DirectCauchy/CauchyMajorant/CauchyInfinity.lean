module

public import Cantor.InverseSpectral.DirectCauchy.CauchyMajorant.GapResolvent
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The actual compactly supported Cauchy transform at planar infinity

The limit is along the full complex cobounded filter, including real
exterior approaches. The proof uses the literal integral and a uniform
bound by 2 on the unit-interval support. No angular limit is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter MeasureTheory Set TauCeti
open scoped Topology

theorem tendsto_mul_cauchy_transform_cobounded {K : Set ℝ}
    (hKsub : K⊆Icc (0:ℝ) 1) (nu : Measure ℝ) [IsFiniteMeasure nu]
    (hs : ∀ᵐt∂nu,t∈K) :
    Tendsto (fun z : ℂ => z*resolventTransform nu z) (cobounded ℂ)
      (𝓝 (-(nu.real univ:ℂ))) := by
  have hF (z : ℂ) : AEStronglyMeasurable (fun t : ℝ => z*((t:ℂ)-z)⁻¹) nu := by
    fun_prop
  have hb : ∀ᶠz in cobounded ℂ,∀ᵐ(t : ℝ)∂nu,‖z*((t:ℂ)-z)⁻¹‖≤(2:ℝ) := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (2:ℝ)] with z hz
    filter_upwards [hs] with t ht
    have ht01 := hKsub ht
    have ht1 : ‖(t:ℂ)‖≤1 := by
      simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht01.1] using ht01.2
    have hden : ‖z‖/2≤‖(t:ℂ)-z‖ := by
      have h := norm_le_norm_sub_add z (t:ℂ)
      rw [norm_sub_rev z (t:ℂ)] at h
      linarith
    have hden0 : 0<‖(t:ℂ)-z‖ := (by linarith : 0<‖z‖/2).trans_le hden
    rw [norm_mul,norm_inv,←div_eq_mul_inv]
    exact (div_le_iff₀ hden0).mpr (by linarith)
  have hlim (t : ℝ) :
      Tendsto (fun z : ℂ => z*((t:ℂ)-z)⁻¹) (cobounded ℂ) (𝓝 (-1)) := by
    have hi : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
    have hd : Tendsto (fun z : ℂ => (t:ℂ)*z⁻¹-1) (cobounded ℂ) (𝓝 (-1)) := by
      simpa using (hi.const_mul (t:ℂ)).sub_const 1
    have hv := hd.inv₀ (by norm_num : (-1:ℂ)≠0)
    apply (show Tendsto (fun z : ℂ => ((t:ℂ)*z⁻¹-1)⁻¹)
      (cobounded ℂ) (𝓝 (-1)) by simpa using hv).congr'
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (0:ℝ)] with z hz
    have hz0 : z≠0 := norm_pos_iff.mp hz
    have heq : (t:ℂ)*z⁻¹-1=((t:ℂ)-z)/z := by
      field_simp
      <;> ring
    rw [heq,inv_div,div_eq_mul_inv]
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=nu) (fun _ : ℝ => (2:ℝ))
    (Eventually.of_forall hF) hb (integrable_const 2) (Eventually.of_forall hlim)
  have heq (z : ℂ) : (∫t : ℝ,z*((t:ℂ)-z)⁻¹∂nu)=z*resolventTransform nu z := by
    rw [integral_const_mul,resolventTransform_apply]
    simp only [Complex.resolvent_real_eq_inv]
  simpa only [heq,integral_const,Complex.real_smul, mul_neg,mul_one] using h

theorem tendsto_mul_sub_cauchy_transforms_cobounded {K : Set ℝ}
    (hKsub : K⊆Icc (0:ℝ) 1) (nu sigma : Measure ℝ)
    [IsFiniteMeasure nu] [IsFiniteMeasure sigma]
    (hnu : ∀ᵐt∂nu,t∈K) (hsigma : ∀ᵐt∂sigma,t∈K)
    (hmass : nu.real univ=sigma.real univ) :
    Tendsto (fun z : ℂ => z*(resolventTransform nu z-resolventTransform sigma z))
      (cobounded ℂ) (𝓝 0) := by
  have h := (tendsto_mul_cauchy_transform_cobounded hKsub nu hnu).sub
    (tendsto_mul_cauchy_transform_cobounded hKsub sigma hsigma)
  simpa only [hmass,sub_self,←mul_sub] using h

#print axioms tendsto_mul_cauchy_transform_cobounded
#print axioms tendsto_mul_sub_cauchy_transforms_cobounded

end Cantor.InverseSpectral.DirectCauchy
