module

public import Cantor.InverseSpectral.Realization.DirichletPhase
public import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Fatou.Basic

/-!
# Actual boundary values of the constructed phase integral

The bounded phase is integrable for the finite Poisson measure. Tau Ceti's
Schwarz-integral/Poisson-integral identity and genuine Fatou theorem therefore
give vertical boundary values of the imaginary part of the constructed
logarithm. On the proposed spectrum that boundary value is exactly pi/2.

This is a boundary theorem for an actual analytic function, not an assumption
of reflectionlessness for a Schrödinger operator. The latter identification
requires the separate inverse-spectral construction.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization

open Set Filter Complex MeasureTheory TauCeti
open scoped Topology NNReal ENNReal

theorem integrable_phase_poisson {xi : ℝ → ℝ≥0} (hxi : Measurable xi)
    (hbound : ∀ t, xi t ≤ 1) :
    Integrable (fun t => (xi t : ℝ)) upperHalfPlanePoissonMeasure := by
  apply (integrable_const (1 : ℝ)).mono' hxi.coe_nnreal_real.aestronglyMeasurable
  filter_upwards [] with t
  simpa only [Real.norm_eq_abs, abs_of_nonneg (xi t).coe_nonneg] using
    (show (xi t : ℝ) ≤ 1 by exact_mod_cast hbound t)

/-- Exact density conversion for the constructed phase logarithm. -/
theorem kreinLogarithm_phaseMeasure_eq_integral {xi : ℝ → ℝ≥0} (hxi : Measurable xi)
    (z : ℂ) : kreinLogarithm (phaseMeasure xi) z =
      ∫ t, subtractedResolventKernel z t*(xi t : ℝ) := by
  rw [kreinLogarithm, phaseMeasure, integral_withDensity_eq_integral_smul hxi]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [NNReal.smul_def, Complex.real_smul, mul_comm]

/-- The imaginary part of the actual logarithm is pi times the actual
Poisson integral of its real phase. The identity includes real arguments. -/
theorem kreinLogarithm_phaseMeasure_im_eq {xi : ℝ → ℝ≥0} (hxi : Measurable xi)
    (hbound : ∀ t, xi t ≤ 1) (z : ℂ) :
    (kreinLogarithm (phaseMeasure xi) z).im = Real.pi *
      (upperHalfPlanePoissonIntegralFun (fun t => ((xi t : ℝ) : ℂ)) z).re := by
  have hs := re_upperHalfPlaneSchwarzIntegralFun (integrable_phase_poisson hxi hbound) z
  have hre (w : ℂ) : (((Real.pi : ℂ)*I)⁻¹*w).re = Real.pi⁻¹*w.im := by
    simp [← ofReal_inv]
  rw [upperHalfPlaneSchwarzIntegralFun_def,
    ← kreinLogarithm_phaseMeasure_eq_integral hxi z, hre] at hs
  calc
    (kreinLogarithm (phaseMeasure xi) z).im =
        Real.pi*(Real.pi⁻¹*(kreinLogarithm (phaseMeasure xi) z).im) := by
      rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
    _ = _ := congrArg (Real.pi*·) hs

/-- Almost-everywhere vertical boundary values of the constructed logarithm,
from the genuine Fatou theorem for the actual Poisson integral. -/
theorem ae_tendsto_kreinLogarithm_phaseMeasure_im {xi : ℝ → ℝ≥0}
    (hxi : Measurable xi) (hbound : ∀ t, xi t ≤ 1) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun y : ℝ => (kreinLogarithm (phaseMeasure xi) ((x : ℂ)+y*I)).im)
        (𝓝[>] 0) (𝓝 (Real.pi*(xi x : ℝ))) := by
  have hfatou := ae_tendsto_vertical_upperHalfPlanePoissonIntegralFun
    (integrable_phase_poisson hxi hbound).ofReal
  filter_upwards [hfatou] with x hx
  have hre : Tendsto (fun y : ℝ =>
      (upperHalfPlanePoissonIntegralFun (fun t => ((xi t : ℝ) : ℂ)) ((x : ℂ)+y*I)).re)
      (𝓝[>] 0) (𝓝 (xi x : ℝ)) := by
    simpa [Function.comp_def] using
      Complex.continuous_re.continuousAt.tendsto.comp hx
  have hlim : Tendsto (fun y : ℝ => Real.pi*
      (upperHalfPlanePoissonIntegralFun (fun t => ((xi t : ℝ) : ℂ)) ((x : ℂ)+y*I)).re)
      (𝓝[>] 0) (𝓝 (Real.pi*(xi x : ℝ))) := tendsto_const_nhds.mul hre
  exact hlim.congr fun y => (kreinLogarithm_phaseMeasure_im_eq hxi hbound _).symm

/-- On the proposed spectral set the actual logarithmic phase has the
reflectionless boundary value pi/2 almost everywhere. -/
theorem ae_tendsto_dirichletKreinLogarithm_im {ι : Type*} [Countable ι]
    {E : Set ℝ} (hE : MeasurableSet E) (a mu : ι → ℝ) :
    ∀ᵐ x : ℝ ∂volume, x∈E →
      Tendsto (fun y : ℝ =>
        (kreinLogarithm (phaseMeasure (dirichletPhase E a mu)) ((x : ℂ)+y*I)).im)
        (𝓝[>] 0) (𝓝 (Real.pi/2)) := by
  filter_upwards [ae_tendsto_kreinLogarithm_phaseMeasure_im
    (measurable_dirichletPhase hE a mu) (dirichletPhase_le_one E a mu)] with x hx
  intro hxE
  simpa only [dirichletPhase_eq_half hxE, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat, mul_one_div] using hx

#print axioms integrable_phase_poisson
#print axioms kreinLogarithm_phaseMeasure_eq_integral
#print axioms kreinLogarithm_phaseMeasure_im_eq
#print axioms ae_tendsto_kreinLogarithm_phaseMeasure_im
#print axioms ae_tendsto_dirichletKreinLogarithm_im

end Cantor.InverseSpectral.Realization
