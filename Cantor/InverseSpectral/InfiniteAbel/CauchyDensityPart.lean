module

public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.MeasureTrace
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # The literal finite absolutely continuous part of a Cauchy measure

The nonnegative real Radon--Nikodym density is globally integrable.
Its actual weighted measure is finite and dominated by the original
measure. No claim that the singular part vanishes is made here.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Set TauCeti
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

def cauchyRNDensity (nu : Measure ℝ) (t : ℝ) : ℝ := (nu.rnDeriv volume t).toReal

def cauchyACPart (nu : Measure ℝ) : Measure ℝ :=
  volume.withDensity (fun t=>ENNReal.ofReal (cauchyRNDensity nu t))

theorem integrable_cauchyRNDensity (nu : Measure ℝ) [IsFiniteMeasure nu] :
    Integrable (cauchyRNDensity nu) volume := by
  have h := Measure.integrableOn_toReal_rnDeriv (μ := nu) (ν := volume) (measure_ne_top nu univ)
  rw [integrableOn_univ] at h
  convert! h using 1

theorem cauchyACPart_le (nu : Measure ℝ) [IsFiniteMeasure nu] : cauchyACPart nu≤nu := by
  exact (withDensity_mono (Eventually.of_forall (fun t=>ENNReal.ofReal_toReal_le))).trans
    (Measure.withDensity_rnDeriv_le nu volume)

instance finite_cauchyACPart (nu : Measure ℝ) [IsFiniteMeasure nu] : IsFiniteMeasure (cauchyACPart nu) :=
  ⟨lt_of_le_of_lt (cauchyACPart_le nu univ) (measure_lt_top nu univ)⟩

theorem cauchyRNDensity_zero_off_support {K : Set ℝ} (nu : Measure ℝ) [IsFiniteMeasure nu]
    (hs : ∀ᵐt∂nu,t∈K) : ∀ᵐt∂volume,t∉K → cauchyRNDensity nu t=0 := by
  filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae volume hs] with t ht htK
  have hz : nu.rnDeriv volume t=0 := by
    by_contra hn
    exact htK (ht hn)
  simp only [cauchyRNDensity,hz,ENNReal.toReal_zero]

theorem resolventTransform_cauchyACPart (nu : Measure ℝ) [IsFiniteMeasure nu] (z : ℂ) :
    resolventTransform (cauchyACPart nu) z=CauchyTransform.densityCauchyIntegral (cauchyRNDensity nu) z := by
  exact CauchyTransform.resolventTransform_eq_densityCauchyIntegral
    (integrable_cauchyRNDensity nu) (Eventually.of_forall (fun _=>ENNReal.toReal_nonneg)) rfl z

#print axioms integrable_cauchyRNDensity
#print axioms cauchyACPart_le
#print axioms cauchyRNDensity_zero_off_support
#print axioms resolventTransform_cauchyACPart

end Cantor.InverseSpectral.InfiniteAbel
