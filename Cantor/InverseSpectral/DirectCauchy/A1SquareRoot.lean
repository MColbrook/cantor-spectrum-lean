module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Average

/-! # The actual square-root moment consequence of a pointwise A1 bound

A lower pointwise weight bound on a finite measure space implies the
reverse square-root inequality by integrating its square root and then
squaring. Square-root integrability is derived from actual L1 control.
This is a supporting A1 implication; no A1 property is asserted for the
constructed harmonic measure until its boundary comparison is proved.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory
open scoped Topology

theorem integrable_sqrt_of_nonneg_integrable {X : Type*} [MeasurableSpace X]
    {mu : Measure X} [IsFiniteMeasure mu] {w : X→ℝ}
    (hw : Integrable w mu) (hw0 : ∀ᵐx∂mu,0≤w x) :
    Integrable (fun x => Real.sqrt (w x)) mu := by
  apply (hw.add (integrable_const (1:ℝ))).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hw.aestronglyMeasurable)
  filter_upwards [hw0] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt (w x)≤w x+1
  nlinarith [Real.sq_sqrt hx,sq_nonneg (Real.sqrt (w x)-1)]

theorem measure_sq_mul_le_mul_integral_sqrt_sq {X : Type*} [MeasurableSpace X]
    {mu : Measure X} [IsFiniteMeasure mu] {w : X→ℝ} {I B : ℝ}
    (hw : Integrable w mu) (hw0 : ∀ᵐx∂mu,0≤w x) (hI : 0≤I) (hB : 0≤B)
    (hpoint : ∀ᵐx∂mu,I≤B*w x) :
    (mu.real Set.univ)^2*I≤B*(∫x,Real.sqrt (w x)∂mu)^2 := by
  have hsqrt := integrable_sqrt_of_nonneg_integrable hw hw0
  have hroot : ∀ᵐx∂mu,Real.sqrt I≤Real.sqrt B*Real.sqrt (w x) := by
    filter_upwards [hpoint] with x hx
    have h := Real.sqrt_le_sqrt hx
    simpa only [Real.sqrt_mul hB] using! h
  have hint := integral_mono_ae (integrable_const (Real.sqrt I)) (hsqrt.const_mul (Real.sqrt B)) hroot
  have hint' : mu.real Set.univ*Real.sqrt I≤Real.sqrt B*(∫x,Real.sqrt (w x)∂mu) := by
    simpa only [integral_const,integral_const_mul,smul_eq_mul,measureReal_def] using! hint
  have hmass : 0≤mu.real Set.univ := measureReal_nonneg
  have hsq := pow_le_pow_left₀ (mul_nonneg hmass (Real.sqrt_nonneg I)) hint' 2
  simpa only [mul_pow,Real.sq_sqrt hI,Real.sq_sqrt hB] using! hsq

#print axioms integrable_sqrt_of_nonneg_integrable
#print axioms measure_sq_mul_le_mul_integral_sqrt_sq

end Cantor.InverseSpectral.DirectCauchy
