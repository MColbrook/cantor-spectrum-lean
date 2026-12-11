module

public import Cantor.InverseSpectral.DirectCauchy.NontangentialClass
public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.MeasureTrace

/-! # Exact Cauchy jump algebra for actual integrable imaginary traces -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter MeasureTheory Set TauCeti
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

theorem boundaryCauchyIntegral_pure_imaginary (K : Set ℝ) (v : ℝ→ℝ) (z : ℂ) :
    boundaryCauchyIntegral K (fun t=>I*(Real.pi*v t : ℂ)) (fun t=> -(I*(Real.pi*v t : ℂ))) z=
      ∫t in K,(v t : ℂ)/((t : ℂ)-z) := by
  unfold boundaryCauchyIntegral
  have heq : (fun t : ℝ=>(I*(Real.pi*v t : ℂ)- -(I*(Real.pi*v t : ℂ)))/((t : ℂ)-z))=
      fun t=>(((2*Real.pi : ℝ) : ℂ)*I)*((v t : ℂ)/((t : ℂ)-z)) := by
    funext t
    push_cast
    ring
  rw [heq,integral_const_mul]
  field_simp [Real.pi_ne_zero,I_ne_zero]

theorem densityCauchyIntegral_eq_setIntegral {K : Set ℝ} (hK : MeasurableSet K)
    {v : ℝ→ℝ} (hvK : ∀ᵐt∂volume,t∉K → v t=0) (z : ℂ) :
    CauchyTransform.densityCauchyIntegral v z=∫t in K,(v t : ℂ)/((t : ℂ)-z) := by
  unfold CauchyTransform.densityCauchyIntegral
  rw [←integral_indicator hK]
  apply integral_congr_ae
  filter_upwards [hvK] with t ht
  by_cases htK : t∈K
  · simp only [indicator_of_mem htK]
  · simp only [indicator_of_notMem htK,ht htK,ofReal_zero,zero_div]

theorem boundaryCauchyIntegral_density_difference {K : Set ℝ} (hK : MeasurableSet K)
    {v w : ℝ→ℝ} (hv : Integrable v volume) (hw : Integrable w volume)
    (hvK : ∀ᵐt∂volume,t∉K → v t=0) (hwK : ∀ᵐt∂volume,t∉K → w t=0)
    {z : ℂ} (hz : z.im≠0) :
    boundaryCauchyIntegral K (fun t=>I*(Real.pi*(v t-w t) : ℂ))
      (fun t=> -(I*(Real.pi*(v t-w t) : ℂ))) z=
      CauchyTransform.densityCauchyIntegral v z-CauchyTransform.densityCauchyIntegral w z := by
  have hoff : ∀ᵐt∂volume,t∉K → (v t-w t)=0 := by
    filter_upwards [hvK,hwK] with t ht hs hK
    rw [ht hK,hs hK,sub_self]
  simp only [←ofReal_sub]
  rw [boundaryCauchyIntegral_pure_imaginary,←densityCauchyIntegral_eq_setIntegral hK hoff]
  unfold CauchyTransform.densityCauchyIntegral
  have hfn : (fun t : ℝ=>((v t-w t : ℝ) : ℂ)/((t : ℂ)-z))=
      fun t=>(v t : ℂ)/((t : ℂ)-z)-(w t : ℂ)/((t : ℂ)-z) := by
    funext t
    rw [ofReal_sub,sub_div]
  rw [hfn]
  convert! integral_sub (integrable_div_ofReal_sub hv.ofReal hz) (integrable_div_ofReal_sub hw.ofReal hz) using 1

#print axioms boundaryCauchyIntegral_pure_imaginary
#print axioms densityCauchyIntegral_eq_setIntegral
#print axioms boundaryCauchyIntegral_density_difference

end Cantor.InverseSpectral.InfiniteAbel
