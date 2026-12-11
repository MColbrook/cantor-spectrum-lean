module

public import Cantor.EuclideanTensor.OperatorScaleSpectrum

/-! Absolutely continuous actual spectral measures under nonzero scaling. -/

@[expose] public noncomputable section

namespace Cantor.EuclideanTensor

open TauCeti MeasureTheory

theorem measure_map_real_scale_ac {mu : Measure ℝ} (hmu : mu ≪ volume)
    {a : ℝ} (ha : a≠0) : Measure.map (fun x : ℝ=>a*x) mu ≪ volume := by
  have hq : QuasiMeasurePreserving (fun x : ℝ=>a*x) (volume:Measure ℝ) volume := by
    simpa only [smul_eq_mul] using Measure.quasiMeasurePreserving_smul (volume:Measure ℝ) ha
  have hf : Measurable (fun x : ℝ=>a*x) := measurable_const.mul measurable_id
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [Measure.map_apply hf hs]
  apply hmu
  have hzero := hq.absolutelyContinuous hz
  rwa [Measure.map_apply hf hs] at hzero

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

theorem operatorPureAC_real_scale (A : H→ₗ.[ℂ]H) (hA : IsSelfAdjoint A)
    {a : ℝ} (ha : a≠0) (hAC : ∀ x,(A.spectralPVM hA).diag x ≪ volume) :
    ∀ x,(((a:ℂ) • A).spectralPVM (selfAdjoint_real_scale A hA ha)).diag x ≪ volume := by
  intro x
  rw [spectralPVM_real_scale A hA ha,TauCeti.ProjValMeasure.map_diag]
  exact measure_map_real_scale_ac (hAC x) ha

theorem operatorPureAC_conj (A : H→ₗ.[ℂ]H) (hA : IsSelfAdjoint A) (U : H≃ₗᵢ[ℂ]H')
    (hAC : ∀ x,(A.spectralPVM hA).diag x ≪ volume) :
    ∀ x,((A.conj (U.toContinuousLinearEquiv : H≃ₗ[ℂ]H')).spectralPVM (hA.conj U)).diag x ≪ volume := by
  intro x
  rw [LinearPMap.spectralPVM_conj hA U,TauCeti.ProjValMeasure.conj_diag]
  exact hAC _

#print axioms measure_map_real_scale_ac
#print axioms operatorPureAC_real_scale
#print axioms operatorPureAC_conj

end Cantor.EuclideanTensor
