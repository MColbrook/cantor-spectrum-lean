module

public import Cantor.InverseSpectral.InfiniteAbel.ActualDivisorAbsoluteContinuity

/-! # Exact mass one after the genuine divisor absolute-continuity proof

The literal Radon--Nikodym boundary density has ordinary integral one,
also when integrated only on the actual compact carrier. This follows
from the proved measure identity and probability normalization, rather
than an inequality or an assumed absence of singular mass.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Set TauCeti
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

theorem integral_cauchyRNDensity_eq_one (nu : ProbabilityMeasure ℝ)
    (heq : (nu : Measure ℝ)=cauchyACPart (nu : Measure ℝ)) :
    (∫t,cauchyRNDensity (nu : Measure ℝ) t)=1 := by
  have hi := integrable_cauchyRNDensity (nu : Measure ℝ)
  have hnon : ∀ᵐt∂volume,0≤cauchyRNDensity (nu : Measure ℝ) t :=
    Eventually.of_forall (fun _=>ENNReal.toReal_nonneg)
  calc
    _=∫_t : ℝ,(1 : ℝ)∂cauchyACPart (nu : Measure ℝ) := by
      change _=∫_t : ℝ,(1 : ℝ)∂volume.withDensity (fun t=>ENNReal.ofReal (cauchyRNDensity (nu : Measure ℝ) t))
      rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hi.aestronglyMeasurable.aemeasurable hnon]
      simp only [smul_eq_mul,mul_one]
    _=1 := by rw [←heq];simp

theorem setIntegral_cauchyRNDensity_eq_one {K : Set ℝ} (hK : MeasurableSet K)
    (nu : ProbabilityMeasure ℝ) (hs : ∀ᵐt∂(nu : Measure ℝ),t∈K)
    (heq : (nu : Measure ℝ)=cauchyACPart (nu : Measure ℝ)) :
    (∫t in K,cauchyRNDensity (nu : Measure ℝ) t)=1 := by
  rw [←integral_cauchyRNDensity_eq_one nu heq,←integral_indicator hK]
  apply integral_congr_ae
  filter_upwards [cauchyRNDensity_zero_off_support (nu : Measure ℝ) hs] with t ht
  by_cases htK : t∈K
  · simp only [indicator_of_mem htK]
  · simp only [indicator_of_notMem htK,ht htK]

#print axioms integral_cauchyRNDensity_eq_one
#print axioms setIntegral_cauchyRNDensity_eq_one

end Cantor.InverseSpectral.InfiniteAbel
