module

public import Cantor.InverseSpectral.HomogeneousPW.LogPotentialBounds
public import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
public import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Genuine harmonicity of the literal boundary logarithmic potential

Lebesgue measure restricted to the bounded allocated real set is mapped
to the complex plane. The canonical harmonic-integral theorem applies
off its actual compact carrier. Its integral is proved equal to the
literal real-boundary integral used by the quantitative estimates.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Real Complex TauCeti InnerProductSpace Metric Bornology Filter
open scoped Topology ENNReal

theorem boundaryLogIntegral_harmonic {A : Set ℝ} (hA : MeasurableSet A) (hb : IsBounded A) :
    HarmonicOnNhd (boundaryLogIntegral A) (Complex.ofReal '' closure A)ᶜ := by
  let μR : Measure ℝ := volume.restrict A
  haveI : IsFiniteMeasure μR := ⟨by simpa only [μR,Measure.restrict_apply_univ] using hb.measure_lt_top⟩
  let μ : Measure ℂ := Measure.map Complex.ofReal μR
  let K : Set ℂ := Complex.ofReal '' closure A
  have hK : IsCompact K := hb.isCompact_closure.image Complex.continuous_ofReal
  have hμ : μ Kᶜ=0 := by
    rw [Measure.map_apply Complex.continuous_ofReal.measurable hK.measurableSet.compl,
      Measure.restrict_apply (Complex.continuous_ofReal.measurable hK.measurableSet.compl)]
    have hempty : Complex.ofReal ⁻¹' Kᶜ∩A=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hx.1 ⟨x,subset_closure hx.2,rfl⟩
    rw [hempty,measure_empty]
  have hk : ∀z : ℂ,z≠0 → HarmonicAt (fun w : ℂ=>Real.log ‖w‖) z := by
    intro z hz
    simpa only [sub_zero] using harmonicAt_log_norm_sub_of_finrank_eq_two Complex.finrank_real_complex (a:=0) hz
  have hraw := harmonicOnNhd_integral_comp_sub_mul (σ:=μ) (g:=fun _=>(1:ℝ)) hk hK hμ (integrable_const 1)
  have heq : (fun z : ℂ=>∫w : ℂ,Real.log ‖z-w‖*(1:ℝ)∂μ)=boundaryLogIntegral A := by
    funext z
    simp only [mul_one]
    exact integral_map_of_stronglyMeasurable Complex.continuous_ofReal.measurable
      ((Real.measurable_log.comp (by fun_prop : Measurable (fun w : ℂ=>‖z-w‖))).stronglyMeasurable)
  rw [heq] at hraw
  exact hraw

theorem boundaryLogPotential_harmonic {A : Set ℝ} (hA : MeasurableSet A) (hb : IsBounded A) :
    HarmonicOnNhd (boundaryLogPotential A) (Complex.ofReal '' closure A)ᶜ := by
  have heq : boundaryLogPotential A=(volume.real A)⁻¹ • boundaryLogIntegral A := by
    funext z
    change boundaryLogIntegral A z/volume.real A=(volume.real A)⁻¹*boundaryLogIntegral A z
    rw [div_eq_mul_inv,mul_comm]
  rw [heq]
  exact (boundaryLogIntegral_harmonic hA hb).const_smul

#print axioms boundaryLogIntegral_harmonic
#print axioms boundaryLogPotential_harmonic

end Cantor.InverseSpectral.HomogeneousPW
