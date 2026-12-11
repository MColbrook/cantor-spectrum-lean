module

public import Cantor.EuclideanTensor.FiniteCoordinates
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralIntegral

/-! Genuine nonzero real scaling of self-adjoint operators and their PVMs. -/

@[expose] public noncomputable section

namespace Cantor.EuclideanTensor

open TauCeti MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem spectralIntegral_real_scale (A : H→ₗ.[ℂ]H) (hA : IsSelfAdjoint A)
    {a : ℝ} (ha : a≠0) :
    (A.spectralPVM hA).spectralIntegral (fun t : ℝ => ((a*t:ℝ):ℂ))
      (Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_id))=
        (a:ℂ) • A := by
  have h := (A.spectralPVM hA).spectralIntegral_smul
    (c:=(a:ℂ)) (by exact_mod_cast ha) Complex.continuous_ofReal.measurable
  simpa only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    hA.spectralIntegral_ofReal_spectralPVM] using! h

theorem selfAdjoint_real_scale (A : H→ₗ.[ℂ]H) (hA : IsSelfAdjoint A)
    {a : ℝ} (ha : a≠0) : IsSelfAdjoint ((a:ℂ) • A) := by
  have h := (A.spectralPVM hA).isSelfAdjoint_spectralIntegral_ofReal
    (measurable_const.mul measurable_id : Measurable (fun t : ℝ => a*t))
  simp only [Pi.mul_apply] at h
  rwa [spectralIntegral_real_scale A hA ha] at h

theorem spectralPVM_real_scale (A : H→ₗ.[ℂ]H) (hA : IsSelfAdjoint A)
    {a : ℝ} (ha : a≠0) :
    ((a:ℂ) • A).spectralPVM (selfAdjoint_real_scale A hA ha)=
      (A.spectralPVM hA).map (fun t : ℝ => a*t) (measurable_const.mul measurable_id) := by
  exact (selfAdjoint_real_scale A hA ha).spectralPVM_eq_map_of_spectralIntegral_ofReal_eq
    (A.spectralPVM hA) (measurable_const.mul measurable_id) (spectralIntegral_real_scale A hA ha)

#print axioms selfAdjoint_real_scale
#print axioms spectralPVM_real_scale

end Cantor.EuclideanTensor
