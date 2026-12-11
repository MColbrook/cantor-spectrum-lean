module

public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasurePoint
public import TauCeti.MeasureTheory.Integral.Lebesgue.CompactlySupported

/-! # Genuine compact-measure domination from continuous integral bounds

The actual real integral inequality is converted to the canonical
nonnegative compactly supported test criterion. This reuses TauCeti's
proved measure comparison theorem; no test-to-measure order principle
is assumed. The scaled variant keeps the exact actual constant.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open MeasureTheory Set TauCeti TopologicalSpace
open scoped CompactlySupported

theorem compact_measure_le_of_continuous_integral_le {X : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {mu nu : Measure X} [mu.Regular] [nu.Regular]
    (htest : ∀f : C(X,ℝ),0≤f → (∫x,f x∂mu)≤∫x,f x∂nu) : mu≤nu := by
  apply measure_le_of_lintegral_le_on_compactlySupported
  intro f
  let g : C(X,ℝ) := ⟨fun x => (f x:ℝ),NNReal.continuous_coe.comp f.continuous⟩
  have hgmu : Integrable g mu := by
    simpa using! g.continuous.continuousOn.integrableOn_compact (μ:=mu) isCompact_univ
  have hgnu : Integrable g nu := by
    simpa using! g.continuous.continuousOn.integrableOn_compact (μ:=nu) isCompact_univ
  rw [lintegral_coe_eq_integral (fun x => f x) hgmu,
    lintegral_coe_eq_integral (fun x => f x) hgnu]
  exact ENNReal.ofReal_le_ofReal (htest g (fun x => (f x).property))

theorem compact_measure_le_smul_of_continuous_integral_le {X : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {mu nu : Measure X} [mu.Regular] [nu.Regular] {C : ℝ} (hC : 0≤C)
    (htest : ∀f : C(X,ℝ),0≤f → (∫x,f x∂mu)≤C*(∫x,f x∂nu)) :
    mu≤ENNReal.ofReal C•nu := by
  letI : (ENNReal.ofReal C•nu).Regular := Measure.Regular.smul ENNReal.ofReal_ne_top
  apply compact_measure_le_of_continuous_integral_le
  intro f hf
  rw [integral_smul_measure,ENNReal.toReal_ofReal hC,smul_eq_mul]
  exact htest f hf

#print axioms compact_measure_le_of_continuous_integral_le
#print axioms compact_measure_le_smul_of_continuous_integral_le

end Cantor.InverseSpectral.DirectCauchy
