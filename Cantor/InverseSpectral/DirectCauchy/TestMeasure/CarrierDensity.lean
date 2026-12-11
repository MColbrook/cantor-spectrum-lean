module

public import Cantor.InverseSpectral.DirectCauchy.TestMeasure.AbsoluteContinuity
public import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # A genuine nonnegative integrable density supported on the carrier

The density is the real Radon--Nikodym derivative, extended by zero off
the actual carrier. The measure identity is proved from absolute
continuity; neither this identity nor integrability is a premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

def carrierDensity (K : Set ℝ) (mu : Measure ℝ) : ℝ → ℝ :=
  K.indicator (fun x => (mu.rnDeriv volume x).toReal)

theorem measurable_carrierDensity {K : Set ℝ} (hK : MeasurableSet K) (mu : Measure ℝ) :
    Measurable (carrierDensity K mu) :=
  (mu.measurable_rnDeriv volume).ennreal_toReal.indicator hK

theorem carrierDensity_nonneg (K : Set ℝ) (mu : Measure ℝ) (x : ℝ) :
    0 ≤ carrierDensity K mu x := indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) x

theorem carrierDensity_zero_off {K : Set ℝ} (mu : Measure ℝ) {x : ℝ} (hx : x ∉ K) :
    carrierDensity K mu x = 0 := indicator_of_notMem hx _

theorem integrable_carrierDensity {K : Set ℝ} (hK : MeasurableSet K)
    (mu : Measure ℝ) [IsFiniteMeasure mu] : Integrable (carrierDensity K mu) := by
  have hi : Integrable (fun x => (mu.rnDeriv volume x).toReal) := by
    exact integrableOn_univ.mp
      (Measure.integrableOn_toReal_rnDeriv (μ:=mu) (ν:=volume) (measure_ne_top mu univ))
  exact hi.indicator hK

theorem withDensity_carrierDensity {K : Set ℝ} (hK : MeasurableSet K)
    (mu : Measure ℝ) [IsFiniteMeasure mu] (hmu : ∀ᵐ x ∂mu, x ∈ K) (hac : mu ≪ volume) :
    volume.withDensity (fun x => ENNReal.ofReal (carrierDensity K mu x)) = mu := by
  have heq : (fun x => ENNReal.ofReal (carrierDensity K mu x)) =
      K.indicator (fun x => ENNReal.ofReal (mu.rnDeriv volume x).toReal) := by
    funext x
    by_cases hx : x ∈ K
    · simp only [carrierDensity, indicator_of_mem hx]
    · simp only [carrierDensity, indicator_of_notMem hx, ENNReal.ofReal_zero]
  rw [heq, withDensity_indicator hK, ← restrict_withDensity hK,
    withDensity_congr_ae (mu.ofReal_toReal_rnDeriv volume),
    Measure.withDensity_rnDeriv_eq mu volume hac,
    Measure.restrict_eq_self_of_ae_mem hmu]

theorem setIntegral_carrierDensity {K : Set ℝ} (hK : MeasurableSet K)
    (mu : Measure ℝ) [IsFiniteMeasure mu] (hmu : ∀ᵐ x ∂mu, x ∈ K) (hac : mu ≪ volume)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (∫ x in S, carrierDensity K mu x) = mu.real S := by
  rw [carrierDensity, setIntegral_indicator hK, mu.setIntegral_toReal_rnDeriv hac (S ∩ K)]
  have h := congrArg (fun rho : Measure ℝ => rho.real S) (Measure.restrict_eq_self_of_ae_mem hmu)
  simpa only [Measure.real, Measure.restrict_apply hS] using h

#print axioms measurable_carrierDensity
#print axioms carrierDensity_nonneg
#print axioms carrierDensity_zero_off
#print axioms integrable_carrierDensity
#print axioms withDensity_carrierDensity
#print axioms setIntegral_carrierDensity

end Cantor.InverseSpectral.DirectCauchy
