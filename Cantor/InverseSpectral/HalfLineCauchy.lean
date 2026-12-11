module

public import Cantor.InverseSpectral.KreinDerivative
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The exact half-line baseline phase derivative

The derivative kernel is integrable by the proved Poisson-finite weighted
argument. The improper fundamental theorem of calculus evaluates its actual
integral, including the inverse limit at infinity. This gives the actual
half-line subtracted Cauchy integral derivative −1/z.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral

open Complex MeasureTheory Set TauCeti Filter Topology
open Cantor.InverseSpectral.Realization

theorem tendsto_inverse_real_sub_complex_atTop (z : ℂ) :
    Tendsto (fun t : ℝ => ((t:ℂ)-z)⁻¹) atTop (𝓝 0) := by
  have hr : Tendsto (fun t : ℝ => t-z.re) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b+z.re)] with t ht
    linarith
  have hn : Tendsto (fun t : ℝ => ‖(t:ℂ)-z‖) atTop atTop := by
    apply tendsto_atTop_mono _ hr
    intro t
    simpa only [Complex.sub_re,Complex.ofReal_re] using Complex.re_le_norm ((t:ℂ)-z)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [norm_inv,Function.comp_apply] using! tendsto_inv_atTop_zero.comp hn

theorem poissonFinite_restrict_volume_Ioi (a : ℝ) :
    IsPoissonFinite (volume.restrict (Ioi a)) :=
  poissonFinite_of_le_volume Measure.restrict_le_self

theorem integral_Ioi_inverse_real_sub_complex_sq {z : ℂ} (hz : z.im≠0) (a : ℝ) :
    (∫ t in Ioi a, (((t:ℂ)-z)⁻¹)^2) = ((a:ℂ)-z)⁻¹ := by
  have hi : IntegrableOn (fun t : ℝ => (((t:ℂ)-z)⁻¹)^2) (Ioi a) :=
    poissonFinite_cauchy_square_integrable (poissonFinite_restrict_volume_Ioi a) hz
  have ht := (tendsto_inverse_real_sub_complex_atTop z).neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t (_ : t∈Ici a) => hasDerivAt_neg_inverse_real_sub_complex hz t) hi ht
  simpa only [neg_zero,zero_sub,neg_neg] using h

def halfLineKreinLog (z : ℂ) : ℂ :=
  ∫ t in Ioi (0:ℝ), subtractedResolventKernel z t

theorem hasDerivAt_halfLineKreinLog {z : ℂ} (hz : z.im≠0) :
    HasDerivAt halfLineKreinLog (-z⁻¹) z := by
  have hd := hasDerivAt_kreinLogarithm (poissonFinite_restrict_volume_Ioi 0) hz
  rw [integral_Ioi_inverse_real_sub_complex_sq hz 0] at hd
  simpa only [halfLineKreinLog,kreinLogarithm,Complex.ofReal_zero,zero_sub,inv_neg] using! hd

#print axioms tendsto_inverse_real_sub_complex_atTop
#print axioms poissonFinite_restrict_volume_Ioi
#print axioms integral_Ioi_inverse_real_sub_complex_sq
#print axioms hasDerivAt_halfLineKreinLog

end Cantor.InverseSpectral
