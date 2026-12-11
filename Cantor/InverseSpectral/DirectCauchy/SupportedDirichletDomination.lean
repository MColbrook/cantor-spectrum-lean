module

public import Cantor.InverseSpectral.DirectCauchy.SupportedDirichletPoisson
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # A proved universal domination inequality for actual Dirichlet tests

The supported-boundary comparison at actual planar infinity and the
actual Poisson lower bound yield the continuous-test inequality used
to remove the singular part of harmonic measure. All constants are
universal. No absolute continuity, Radon--Nikodym density, relative A1,
Hardy majorant or Direct Cauchy theorem is an input.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem exists_uniform_supported_dirichlet_test_domination :
    ∃A : ℝ, 1 ≤ A ∧ ∀K : Set ℝ, IsCompact K → 0 < volume.real K →
      ∀P : ℂ → ℝ, Continuous P → HarmonicOnNhd P (realCarrier K)ᶜ →
      (∀z ∈ (realCarrier K)ᶜ, 0 < P z) → (∀z ∈ realCarrier K, P z=0) →
      ∀c r : ℝ, 0 < r → ∀f g : C(ℝ,ℝ), (∀t,0 ≤ f t) →
      (∀t,r ≤ |t-c| → f t=0) → (∀t,r ≤ |t-c| → g t=0) →
      ∀Wf : BoundedDirichletInfinityWitness K (restrictCarrierDatum K f),
      ∀Wg : BoundedDirichletInfinityWitness K (restrictCarrierDatum K g),
      (∀z,0 ≤ Wf.extension z) → (∀z,0 ≤ Wg.extension z) → (∀z,Wg.extension z ≤ 1) →
        Wg.value*(∫t in K,f t) ≤ A*r*Wf.value := by
  obtain ⟨C,hC,hfar⟩ := exists_uniform_scaled_far_infinity_ratio
  refine ⟨10*Real.pi*C,?_,?_⟩
  · have hp := Real.pi_gt_three
    nlinarith
  intro K hK hm P hPc hPh hPp hPz c r hr f g hf hfs hgs Wf Wg hWf hWg hWg1
  let p : ℂ := (c:ℂ)+((2*r:ℝ):ℂ)*I
  have htf := supported_dirichlet_is_scaled_test hK.isClosed hK.isBounded hm f hfs Wf hWf
  have htg := supported_dirichlet_is_scaled_test hK.isClosed hK.isBounded hm g hgs Wg hWg
  have hcross := hfar K hK.isClosed P hPc hPh hPp hPz c (2*r) (by positivity)
    Wg.toBCF Wf.toBCF htg htf Wg.value Wf.value Wg.limit Wf.limit
  have hp : denjoySimilarity c (2*r) I=p := by
    simp only [denjoySimilarity,p,Complex.real_smul]
  rw [hp] at hcross
  change Wg.value*Wf.extension p ≤ C*Wg.extension p*Wf.value at hcross
  have hvf : 0 ≤ Wf.value := Wf.value_nonneg hWf
  have hvg : 0 ≤ Wg.value := Wg.value_nonneg hWg
  have hright : C*Wg.extension p*Wf.value ≤ C*Wf.value := by
    have hCg : C*Wg.extension p ≤ C*1 :=
      mul_le_mul_of_nonneg_left (hWg1 p) (by linarith)
    simpa only [mul_one] using mul_le_mul_of_nonneg_right hCg hvf
  have hlow := supported_dirichlet_poisson_lower hK hr f hf hfs Wf hWf
  have hlow' : (∫t in K,f t)/(10*Real.pi*r) ≤ Wf.extension p := by
    simpa only [p,div_eq_mul_inv,one_mul,mul_comm] using hlow
  have hlow'' : (∫t in K,f t) ≤ (10*Real.pi*r)*Wf.extension p := by
    have h := (div_le_iff₀ (by positivity : 0 < 10*Real.pi*r)).mp hlow'
    simpa only [mul_comm] using h
  calc
    Wg.value*(∫t in K,f t) ≤ Wg.value*((10*Real.pi*r)*Wf.extension p) :=
      mul_le_mul_of_nonneg_left hlow'' hvg
    _ = (10*Real.pi*r)*(Wg.value*Wf.extension p) := by ring
    _ ≤ (10*Real.pi*r)*(C*Wf.value) :=
      mul_le_mul_of_nonneg_left (hcross.trans hright) (by positivity)
    _ = (10*Real.pi*C)*r*Wf.value := by ring

#print axioms exists_uniform_supported_dirichlet_test_domination

end Cantor.InverseSpectral.DirectCauchy
