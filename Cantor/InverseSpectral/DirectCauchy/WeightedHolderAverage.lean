module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Average

/-! # Weighted Holder from a genuine same-measure reverse Holder bound

All quantities are ENNReal. The cross-product form divides by no mass
and includes zero and infinite integrals. The normalized-set version
uses the literal normalized restricted measure underlying setLAverage;
no probability or positive-denominator premise is imposed.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.DirectCauchy

open MeasureTheory Set
open scoped ENNReal

theorem lintegral_weighted_holder_of_reverse_holder {X : Type*} [MeasurableSpace X]
    (m : Measure X) {p q : ℝ} (hpq : p.HolderConjugate q)
    {w g : X→ℝ≥0∞} (hw : AEMeasurable w m) (hg : AEMeasurable g m)
    {C : ℝ≥0∞} (hRH : (∫⁻x,w x^p∂m)≤C*(∫⁻x,w x∂m)^p) :
    (∫⁻x,w x*g x∂m)≤C^(1/p)*(∫⁻x,g x^q∂m)^(1/q)*(∫⁻x,w x∂m) := by
  have hp0 : 0<p := hpq.pos
  have hroot := ENNReal.rpow_le_rpow hRH (by positivity : 0≤1/p)
  have hroot' : (∫⁻x,w x^p∂m)^(1/p)≤C^(1/p)*(∫⁻x,w x∂m) := by
    calc
      _≤(C*(∫⁻x,w x∂m)^p)^(1/p) := hroot
      _=C^(1/p)*(∫⁻x,w x∂m) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0≤1/p),←ENNReal.rpow_mul]
        rw [show p*(1/p)=1 by field_simp,ENNReal.rpow_one]
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq m hpq hw hg
  calc
    (∫⁻x,w x*g x∂m)≤(∫⁻x,w x^p∂m)^(1/p)*(∫⁻x,g x^q∂m)^(1/q) := hh
    _≤(C^(1/p)*(∫⁻x,w x∂m))*(∫⁻x,g x^q∂m)^(1/q) := mul_le_mul hroot' le_rfl zero_le zero_le
    _=C^(1/p)*(∫⁻x,g x^q∂m)^(1/q)*(∫⁻x,w x∂m) := by ac_rfl

theorem setLAverage_weighted_holder_of_reverse_holder {X : Type*} [MeasurableSpace X]
    (m : Measure X) (s : Set X) {p q : ℝ} (hpq : p.HolderConjugate q)
    {w g : X→ℝ≥0∞} (hw : Measurable w) (hg : Measurable g)
    {C : ℝ≥0∞} (hRH : (⨍⁻x in s,w x^p∂m)≤C*(⨍⁻x in s,w x∂m)^p) :
    (⨍⁻x in s,w x*g x∂m)≤C^(1/p)*(⨍⁻x in s,g x^q∂m)^(1/q)*(⨍⁻x in s,w x∂m) := by
  have hRH' : (∫⁻x,w x^p∂(m s)⁻¹•m.restrict s)≤
      C*(∫⁻x,w x∂(m s)⁻¹•m.restrict s)^p := by
    simpa only [setLAverage_eq'] using hRH
  simpa only [setLAverage_eq'] using
    lintegral_weighted_holder_of_reverse_holder ((m s)⁻¹•m.restrict s) hpq
      hw.aemeasurable hg.aemeasurable hRH'

theorem setLAverage_weighted_holder_conjExponent {X : Type*} [MeasurableSpace X]
    (m : Measure X) (s : Set X) {p : ℝ} (hp : 1<p)
    {w g : X→ℝ≥0∞} (hw : Measurable w) (hg : Measurable g)
    {C : ℝ≥0∞} (hRH : (⨍⁻x in s,w x^p∂m)≤C*(⨍⁻x in s,w x∂m)^p) :
    (⨍⁻x in s,w x*g x∂m)≤C^(1/p)*
      (⨍⁻x in s,g x^(Real.conjExponent p)∂m)^(1/(Real.conjExponent p))*(⨍⁻x in s,w x∂m) :=
  setLAverage_weighted_holder_of_reverse_holder m s (Real.HolderConjugate.conjExponent hp) hw hg hRH

#print axioms lintegral_weighted_holder_of_reverse_holder
#print axioms setLAverage_weighted_holder_of_reverse_holder
#print axioms setLAverage_weighted_holder_conjExponent

end Cantor.InverseSpectral.DirectCauchy
