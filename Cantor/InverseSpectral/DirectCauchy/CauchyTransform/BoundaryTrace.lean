module

public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.HardyBound
public import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Limit

/-! # Genuine complex non-tangential and Lp boundary traces of Cauchy transforms

This reuses the canonical Tau Ceti Hardy-p boundary and Poisson convergence
proofs after the actual Cauchy-transform Hardy membership has been derived.
It applies to every real L1 intersection Lp density with 1<p<infinity.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy.CauchyTransform

open Complex Filter MeasureTheory Set TauCeti UpperHalfPlane
open scoped FourierTransform Real ENNReal Convolution Topology

theorem exists_densityCauchyIntegral_boundary_trace {w : ℝ → ℝ}
    (hw : Integrable w volume) {p : ℝ≥0∞} (hp : 1<p) (hpt : p≠∞)
    (hwp : MemLp (fun t : ℝ => (w t:ℂ)) p volume) :
    ∃f : Lp ℂ p (volume:Measure ℝ),
      (∀ᵐ x : ℝ,∀α : ℝ,
        Tendsto (densityCauchyIntegral w) (nontangentialFilter α x) (𝓝 (f x))) ∧
      (∀ᵐ x : ℝ,Tendsto (fun y : ℝ => densityCauchyIntegral w ((x:ℂ)+y*I))
        (𝓝[>] 0) (𝓝 (f x))) ∧
      Tendsto (fun y : ℝ => eLpNorm
        (fun x : ℝ => densityCauchyIntegral w ((x:ℂ)+y*I)-f x) p volume)
        (𝓝[>] 0) (𝓝 0) := by
  have hF := densityCauchyIntegral_memUpperHalfPlaneHardy hw hp hpt hwp
  obtain ⟨f,heq,hnt,hnorm⟩ :=
    hF.exists_eqOn_upperHalfPlanePoissonIntegralFun_and_tendsto_nontangentialFilter hp hpt
  have hv : ∀ᵐ x : ℝ,Tendsto (fun y : ℝ => densityCauchyIntegral w ((x:ℂ)+y*I))
      (𝓝[>] 0) (𝓝 (f x)) := by
    filter_upwards [hnt] with x hx
    exact tendsto_vertical_of_tendsto_nontangentialFilter zero_lt_one (hx 1)
  exact ⟨f,hnt,hv,hF.tendsto_eLpNorm_sub_of_ae_tendsto_slice hp hpt hv⟩

#print axioms exists_densityCauchyIntegral_boundary_trace

end Cantor.InverseSpectral.DirectCauchy.CauchyTransform
