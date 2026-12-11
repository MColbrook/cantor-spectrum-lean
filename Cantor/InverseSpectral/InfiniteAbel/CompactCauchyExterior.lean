module

public import Cantor.InverseSpectral.InfiniteAbel.CompactCauchy

/-! # The genuine compact Cauchy transform has no exterior real zero

For a compact positive measure in [0,1], every inverse distance has the
same strict sign to the left or right of that interval. Actual compact
integrability and strict positivity of the integral prove the assertion.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem integrable_compact_inverse {K : Set ℝ} (hK : IsCompact K) (mu : Measure K)
    [IsFiniteMeasure mu] {z : ℂ} (hz : z∈(realCarrier K)ᶜ) :
    Integrable (fun t : K=>((t.val : ℂ)-z)⁻¹) mu := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hne (t : K) : (t.val : ℂ)-z≠0 := by
    intro heq
    apply hz
    rw [← sub_eq_zero.mp heq]
    exact ⟨by simp,by simpa only [ofReal_re] using t.property⟩
  have hc : Continuous (fun t : K=>((t.val : ℂ)-z)⁻¹) :=
    ((Complex.continuous_ofReal.comp continuous_subtype_val).sub continuous_const).inv₀ hne
  simpa only [integrableOn_univ] using
    hc.continuousOn.integrableOn_compact (μ:=mu) (isCompact_univ : IsCompact (univ : Set K))

theorem re_compactCauchy_real {K : Set ℝ} (hK : IsCompact K) (mu : Measure K)
    [IsFiniteMeasure mu] {x : ℝ} (hx : x∉K) :
    (resolventTransform (compactCauchyMeasure mu) (x : ℂ)).re=∫t : K,(t.val-x)⁻¹ ∂mu := by
  have hxΩ : (x : ℂ)∈(realCarrier K)ᶜ := fun h=>hx (by simpa only [ofReal_re] using h.2)
  have hint := integrable_compact_inverse hK mu hxΩ
  rw [resolventTransform_compactCauchyMeasure]
  have heq : ∀t : K,(((t.val : ℂ)-(x : ℂ))⁻¹).re=(t.val-x)⁻¹ := by
    intro t
    rw [← ofReal_sub,← ofReal_inv,ofReal_re]
  have him := (Complex.reCLM.integral_comp_comm hint).symm
  simpa only [Complex.reCLM_apply,Function.comp_def,heq] using! him

theorem re_compactCauchy_pos_left {K : Set ℝ} (hK : IsCompact K) (hK0 : K⊆Ici (0 : ℝ))
    (mu : Measure K) [IsProbabilityMeasure mu] {x : ℝ} (hx : x<0) :
    0<(resolventTransform (compactCauchyMeasure mu) (x : ℂ)).re := by
  have hxK : x∉K := fun h=>not_lt_of_ge (hK0 h) hx
  have hxΩ : (x : ℂ)∈(realCarrier K)ᶜ := fun h=>hxK (by simpa only [ofReal_re] using h.2)
  have hint := integrable_compact_inverse hK mu hxΩ
  let g : K → ℝ := fun t=>(t.val-x)⁻¹
  have hgi : Integrable g mu := by
    have heq : ∀t : K,(((t.val : ℂ)-(x : ℂ))⁻¹).re=g t := by
      intro t
      rw [← ofReal_sub,← ofReal_inv,ofReal_re]
    simpa only [RCLike.re_eq_complex_re,heq] using! hint.re
  have hg : ∀t,0<g t := fun t=>inv_pos.mpr (by have ht0 : 0≤t.val := hK0 t.property;linarith)
  have hsupp : Function.support g=univ := by ext t;simp only [Function.mem_support,mem_univ,iff_true];exact ne_of_gt (hg t)
  rw [re_compactCauchy_real hK mu hxK]
  exact (integral_pos_iff_support_of_nonneg (fun t=>(hg t).le) hgi).mpr (by rw [hsupp];simp)

theorem re_compactCauchy_neg_right {K : Set ℝ} (hK : IsCompact K) (hK1 : K⊆Iic (1 : ℝ))
    (mu : Measure K) [IsProbabilityMeasure mu] {x : ℝ} (hx : 1<x) :
    (resolventTransform (compactCauchyMeasure mu) (x : ℂ)).re<0 := by
  have hxK : x∉K := fun h=>not_lt_of_ge (hK1 h) hx
  have hxΩ : (x : ℂ)∈(realCarrier K)ᶜ := fun h=>hxK (by simpa only [ofReal_re] using h.2)
  have hint := integrable_compact_inverse hK mu hxΩ
  let g : K → ℝ := fun t=> -((t.val-x)⁻¹)
  have hgi : Integrable g mu := by
    have heq : ∀t : K,(((t.val : ℂ)-(x : ℂ))⁻¹).re= -g t := by
      intro t
      rw [← ofReal_sub,← ofReal_inv,ofReal_re]
      simp only [g,neg_neg]
    have hi := hint.re.neg
    apply hi.congr
    exact Eventually.of_forall (fun t=>by
      change -((((t.val : ℂ)-(x : ℂ))⁻¹).re)=g t
      rw [heq,neg_neg])
  have hg : ∀t,0<g t := by
    intro t
    have ht1 : t.val≤1 := hK1 t.property
    have hpos : 0<(x-t.val)⁻¹ := inv_pos.mpr (by linarith)
    have heq : g t=(x-t.val)⁻¹ := by rw [show x-t.val=-(t.val-x) by ring,inv_neg]
    rw [heq]
    exact hpos
  have hsupp : Function.support g=univ := by ext t;simp only [Function.mem_support,mem_univ,iff_true];exact ne_of_gt (hg t)
  have hpos : 0<∫t,g t∂mu := (integral_pos_iff_support_of_nonneg (fun t=>(hg t).le) hgi).mpr (by rw [hsupp];simp)
  rw [re_compactCauchy_real hK mu hxK]
  have hneg : (∫t : K,(t.val-x)⁻¹∂mu)= -(∫t,g t∂mu) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t=>by change (t.val-x)⁻¹= -(-((t.val-x)⁻¹));rw [neg_neg])
  rw [hneg]
  linarith

#print axioms integrable_compact_inverse
#print axioms re_compactCauchy_real
#print axioms re_compactCauchy_pos_left
#print axioms re_compactCauchy_neg_right

end Cantor.InverseSpectral.InfiniteAbel
