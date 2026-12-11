module

public import Cantor.InverseSpectral.DirectCauchy.VitaliTraceMajorant
public import Cantor.InverseSpectral.DirectCauchy.LowerTracePowers
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Actual positive powers of extended-valued Vitali majorants

The extended-valued function remains lower semicontinuous. Its real
power integral is evaluated exactly, including the null exceptional
infinity values. The finite-exponent Lp conclusion is the standard
kernel-checked `MemLp`, not an informal integrability surrogate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Set
open scoped ENNReal

theorem lowerSemicontinuous_ennreal_positive_power {X : Type*} [TopologicalSpace X]
    {Psi : X→ℝ≥0∞} (hPsi : LowerSemicontinuous Psi) {beta : ℝ} (hbeta : 0<beta) :
    LowerSemicontinuous (fun x => Psi x^beta) := by
  have hcont : Continuous (fun t : ℝ≥0∞ => t^beta) := (ENNReal.orderIsoRpow beta hbeta).continuous
  exact hcont.comp_lowerSemicontinuous hPsi (fun a b hab => ENNReal.rpow_le_rpow hab hbeta.le)

theorem memLp_powered_ennreal_majorant {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {nu : Measure X}
    {Psi : X→ℝ≥0∞} (hPsi : LowerSemicontinuous Psi)
    (hint : Integrable (fun x => (Psi x).toReal) nu) {beta : ℝ} (hbeta : 0<beta) :
    MemLp (fun x => (Psi x^beta).toReal) (ENNReal.ofReal beta⁻¹) nu := by
  have hmeas : AEStronglyMeasurable (fun x => (Psi x^beta).toReal) nu :=
    (lowerSemicontinuous_ennreal_positive_power hPsi hbeta).measurable.ennreal_toReal.aestronglyMeasurable
  apply (integrable_norm_rpow_iff hmeas
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hbeta)).ne' ENNReal.ofReal_ne_top).mp
  convert! hint using 1
  ext x
  rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hbeta.le),←ENNReal.toReal_rpow,
    ←Real.rpow_mul ENNReal.toReal_nonneg,mul_inv_cancel₀ hbeta.ne',Real.rpow_one]

#print axioms lowerSemicontinuous_ennreal_positive_power
#print axioms memLp_powered_ennreal_majorant

end Cantor.InverseSpectral.DirectCauchy
