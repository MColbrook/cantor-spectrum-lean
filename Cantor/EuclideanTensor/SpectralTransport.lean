module

public import Cantor.EuclideanTensor.TensorIdentity
public import Cantor.Operators.CanonicalSpectrumBridge
public import Cantor.ThinSpectrum.LowerBound
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Conj
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Bottom

/-! Spectrum and actual diagonal spectral measures of separated Euclidean
Schrödinger operators, transported through the proved operator identity. -/

@[expose] public noncomputable section

namespace Cantor.EuclideanTensor

open Cantor.Operators Cantor.TensorSpectrum MeasureTheory
open scoped BoundedContinuousFunction Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

def SchrodingerPureAC (V : E→ᵇℝ) : Prop :=
  ∀ x, ((schrodinger V).spectralPVM (schrodinger_isSelfAdjoint E V)).diag x ≪ volume

theorem schrodingerSpectrum_separated (V : E→ᵇℝ) (W : F→ᵇℝ) :
    schrodingerSpectrum (separatedPotential V W)=schrodingerSpectrum V+schrodingerSpectrum W := by
  simp only [schrodingerSpectrum,realSpectrum_eq_canonical]
  rw [schrodinger_separated_eq_tensorSum]
  change ((tensorSum (schrodinger V) (schrodinger W) _ _).conj
    (l2TensorUnitary E F).toContinuousLinearEquiv.toLinearEquiv).realSpectrum=_
  rw [LinearPMap.realSpectrum_conj _ (l2TensorUnitary E F).toContinuousLinearEquiv]
  exact tensorSum_realSpectrum _ _ _ _
    (Cantor.ThinSpectrum.schrodinger_re_inner_lower V)
    (Cantor.ThinSpectrum.schrodinger_re_inner_lower W)

theorem schrodingerPureAC_separated_left (V : E→ᵇℝ) (W : F→ᵇℝ)
    (hV : SchrodingerPureAC V) : SchrodingerPureAC (separatedPotential V W) := by
  intro x
  have hAC := tensorSum_absolutelyContinuous_of_left (schrodinger V) (schrodinger W)
    (schrodinger_isSelfAdjoint E V) (schrodinger_isSelfAdjoint F W) hV
  simp only [tensorSum_eq_schrodinger_conj V W] at hAC
  have hAC' : ∀ z, (((schrodinger (separatedPotential V W)).conj
      (l2TensorUnitary E F).symm.toContinuousLinearEquiv.toLinearEquiv).spectralPVM
      ((schrodinger_isSelfAdjoint _ _).conj (l2TensorUnitary E F).symm)).diag z ≪ volume := by
        simpa only [LinearIsometryEquiv.toContinuousLinearEquiv] using! hAC
  rw [LinearPMap.spectralPVM_conj (schrodinger_isSelfAdjoint (EuclideanProd E F)
    (separatedPotential V W)) (l2TensorUnitary E F).symm] at hAC'
  simpa only [TauCeti.ProjValMeasure.conj_diag,
    LinearIsometryEquiv.symm_symm,LinearIsometryEquiv.apply_symm_apply] using
    hAC' ((l2TensorUnitary E F).symm x)

theorem schrodingerPureAC_separated_right (V : E→ᵇℝ) (W : F→ᵇℝ)
    (hW : SchrodingerPureAC W) : SchrodingerPureAC (separatedPotential V W) := by
  intro x
  have hAC := tensorSum_absolutelyContinuous_of_right (schrodinger V) (schrodinger W)
    (schrodinger_isSelfAdjoint E V) (schrodinger_isSelfAdjoint F W) hW
  simp only [tensorSum_eq_schrodinger_conj V W] at hAC
  have hAC' : ∀ z, (((schrodinger (separatedPotential V W)).conj
      (l2TensorUnitary E F).symm.toContinuousLinearEquiv.toLinearEquiv).spectralPVM
      ((schrodinger_isSelfAdjoint _ _).conj (l2TensorUnitary E F).symm)).diag z ≪ volume := by
        simpa only [LinearIsometryEquiv.toContinuousLinearEquiv] using! hAC
  rw [LinearPMap.spectralPVM_conj (schrodinger_isSelfAdjoint (EuclideanProd E F)
    (separatedPotential V W)) (l2TensorUnitary E F).symm] at hAC'
  simpa only [TauCeti.ProjValMeasure.conj_diag,
    LinearIsometryEquiv.symm_symm,LinearIsometryEquiv.apply_symm_apply] using
    hAC' ((l2TensorUnitary E F).symm x)

#print axioms schrodingerSpectrum_separated
#print axioms schrodingerPureAC_separated_left
#print axioms schrodingerPureAC_separated_right

end Cantor.EuclideanTensor

