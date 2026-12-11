module

public import Cantor.Operators.PerronGreen
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
public import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import all Mathlib.Basic.Complex.Basic

/-! # Exact actual Green source identity against genuine test functions

The canonical planar Newtonian fundamental solution supplies the exact
coefficient 2*pi. The actual harmonic Perron correction contributes zero.
All logarithmic and correction integrability needed for splitting the
Bochner integral is proved, rather than relying on totalized integrals.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Topology ContDiff Gradient Laplacian Distributions

theorem poleLog_eq_planarNewtonianKernel (p z : ℂ) :
    poleLog p z= -(2*Real.pi)*planarNewtonianKernel (z-p) := by
  rw [poleLog,planarNewtonianKernel_def]
  field_simp [Real.pi_ne_zero]

theorem integrable_laplacian_test_mul_poleLog {Ω : Opens ℂ} (φ : 𝓓(Ω,ℝ)) (p : ℂ) :
    Integrable (fun z=>Δ (φ : ℂ→ℝ) z*poleLog p z) := by
  have h := (integrable_laplacian_mul_planarNewtonianKernel_sub
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport p).const_mul (-(2*Real.pi))
  convert h using 1
  funext z
  rw [poleLog_eq_planarNewtonianKernel]
  ring

theorem integral_laplacian_test_mul_poleLog {Ω : Opens ℂ} (φ : 𝓓(Ω,ℝ)) (p : ℂ) :
    (∫z,Δ (φ : ℂ→ℝ) z*poleLog p z)=2*Real.pi*φ p := by
  calc
    _ = -(2*Real.pi)*(∫z,Δ (φ : ℂ→ℝ) z*planarNewtonianKernel (z-p)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z=>by dsimp only; rw [poleLog_eq_planarNewtonianKernel];ring)
    _ = _ := by
      rw [integral_laplacian_mul_planarNewtonianKernel_sub
        (φ.contDiff.of_le (by simp)) φ.hasCompactSupport p]
      ring

theorem integrable_laplacian_test_mul_perronCorrection {Ω : Opens ℂ}
    (hb : IsBounded (Ω : Set ℂ)) {p : ℂ} (hp : p∈Ω) (φ : 𝓓(Ω,ℝ)) :
    Integrable (fun z=>Δ (φ : ℂ→ℝ) z*perronSolution Ω (poleLog p) z) := by
  let ψ : 𝓓(Ω,ℝ) := LineDeriv.laplacianCLM ℝ ℂ (𝓓(Ω,ℝ)) φ
  have h := ψ.integrable_smul (μ := volume)
    ((harmonicOnNhd_perronPoleLog Ω.isOpen hb hp).continuousOn.locallyIntegrableOn (μ := volume) Ω.isOpen.measurableSet)
  simpa only [ψ,TestFunction.laplacianCLM_apply,smul_eq_mul] using h

theorem integral_laplacian_test_mul_perronGreen {Ω : Opens ℂ}
    (hb : IsBounded (Ω : Set ℂ)) {p : ℂ} (hp : p∈Ω) (φ : 𝓓(Ω,ℝ)) :
    (∫z,Δ (φ : ℂ→ℝ) z*perronGreen Ω p z)= -(2*Real.pi)*φ p := by
  have hP := integrable_laplacian_test_mul_perronCorrection hb hp φ
  have hlog := integrable_laplacian_test_mul_poleLog φ p
  have hPh := (harmonicOnNhd_perronPoleLog Ω.isOpen hb hp).integral_laplacian_smul_eq_zero (μ := volume) φ
  simp only [smul_eq_mul] at hPh
  calc
    _ = (∫z,Δ (φ : ℂ→ℝ) z*perronSolution Ω (poleLog p) z)-
        (∫z,Δ (φ : ℂ→ℝ) z*poleLog p z) := by
      rw [← integral_sub hP hlog]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z=>by unfold perronGreen;ring)
    _ = _ := by rw [hPh,integral_laplacian_test_mul_poleLog];ring

#print axioms poleLog_eq_planarNewtonianKernel
#print axioms integrable_laplacian_test_mul_poleLog
#print axioms integral_laplacian_test_mul_poleLog
#print axioms integrable_laplacian_test_mul_perronCorrection
#print axioms integral_laplacian_test_mul_perronGreen

end Cantor.Operators
