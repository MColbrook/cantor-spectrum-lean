module

public import Cantor.EuclideanTensor.Coordinates
public import Cantor.EuclideanTensor.SpectralTransport
public import Cantor.Operators.IsometryTransport

/-! Actual finite-dimensional coordinate Schrödinger spectra and pure AC. -/

@[expose] public noncomputable section

namespace Cantor.EuclideanTensor

open Cantor.Operators MeasureTheory
open scoped BoundedContinuousFunction Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem schrodingerSpectrum_isometry (e : E≃ₗᵢ[ℝ]F) (V : E→ᵇℝ) :
    schrodingerSpectrum (isometryPotential e V)=schrodingerSpectrum V := by
  simp only [schrodingerSpectrum,realSpectrum_eq_canonical,schrodinger_isometry_conj]
  exact LinearPMap.realSpectrum_conj _ (isometryL2Equiv e).toContinuousLinearEquiv

theorem schrodingerPureAC_isometry (e : E≃ₗᵢ[ℝ]F) (V : E→ᵇℝ)
    (hV : SchrodingerPureAC V) : SchrodingerPureAC (isometryPotential e V) := by
  have h : ∀ x, (((schrodinger V).conj
      ((isometryL2Equiv e).toContinuousLinearEquiv : L2Space E≃ₗ[ℂ]L2Space F)).spectralPVM
      ((schrodinger_isSelfAdjoint E V).conj (isometryL2Equiv e))).diag x ≪ volume := by
    intro x
    rw [LinearPMap.spectralPVM_conj (schrodinger_isSelfAdjoint E V) (isometryL2Equiv e),
      TauCeti.ProjValMeasure.conj_diag]
    exact hV _
  simpa only [SchrodingerPureAC,schrodinger_isometry_conj] using! h

theorem schrodingerPureAC_isometry_iff (e : E≃ₗᵢ[ℝ]F) (V : E→ᵇℝ) :
    SchrodingerPureAC (isometryPotential e V) ↔ SchrodingerPureAC V := by
  constructor
  · intro h
    have h' := schrodingerPureAC_isometry e.symm (isometryPotential e V) h
    have hp : isometryPotential e.symm (isometryPotential e V)=V := by
      ext x
      simp [isometryPotential]
    rwa [hp] at h'
  · exact schrodingerPureAC_isometry e V

theorem isometryPotential_summed_split {n m : ℕ} (V : Fin (n+m)→(ℝ→ᵇℝ)) :
    isometryPotential (splitCoordinates n m) (summedPotential V)=
      separatedPotential (summedPotential (fun i=>V (Fin.castAdd m i)))
        (summedPotential (fun i=>V (Fin.natAdd n i))) := by
  ext p
  change summedPotential V ((splitCoordinates n m).symm p)=_
  have h := summedPotential_split V ((splitCoordinates n m).symm p)
  simpa only [isometryPotential,BoundedContinuousFunction.compContinuous_apply,
    LinearIsometryEquiv.apply_symm_apply] using h

theorem isometryPotential_summed_one (V : Fin 1→(ℝ→ᵇℝ)) :
    isometryPotential singleCoordinate (summedPotential V)=V 0 := by
  ext x
  change summedPotential V (singleCoordinate.symm x)=V 0 x
  rw [summedPotential_apply,Fin.sum_univ_one]
  congr 1

theorem schrodingerSpectrum_summed_one (V : Fin 1→(ℝ→ᵇℝ)) :
    schrodingerSpectrum (summedPotential V)=schrodingerSpectrum (V 0) := by
  rw [←schrodingerSpectrum_isometry singleCoordinate (summedPotential V),
    isometryPotential_summed_one]

theorem schrodingerSpectrum_summed_split {n m : ℕ} (V : Fin (n+m)→(ℝ→ᵇℝ)) :
    schrodingerSpectrum (summedPotential V)=
      schrodingerSpectrum (summedPotential (fun i=>V (Fin.castAdd m i)))+
        schrodingerSpectrum (summedPotential (fun i=>V (Fin.natAdd n i))) := by
  rw [←schrodingerSpectrum_isometry (splitCoordinates n m) (summedPotential V),
    isometryPotential_summed_split,schrodingerSpectrum_separated]

theorem schrodingerSpectrum_finite_sum (n : ℕ) (V : Fin (n+1)→(ℝ→ᵇℝ)) :
    schrodingerSpectrum (summedPotential V)=∑ i,schrodingerSpectrum (V i) := by
  induction n with
  | zero => simpa using schrodingerSpectrum_summed_one V
  | succ n ih =>
    rw [schrodingerSpectrum_summed_split (n:=n+1) (m:=1),
      ih,schrodingerSpectrum_summed_one]
    rw [Fin.sum_univ_castSucc (fun i=>schrodingerSpectrum (V i))]
    congr 1

theorem schrodingerPureAC_summed_first (n : ℕ) (V : Fin (n+1)→(ℝ→ᵇℝ))
    (hV : SchrodingerPureAC (V 0)) : SchrodingerPureAC (summedPotential V) := by
  induction n with
  | zero =>
    apply (schrodingerPureAC_isometry_iff singleCoordinate (summedPotential V)).mp
    simpa only [isometryPotential_summed_one] using hV
  | succ n ih =>
    apply (schrodingerPureAC_isometry_iff (splitCoordinates (n+1) 1) (summedPotential V)).mp
    rw [isometryPotential_summed_split]
    apply schrodingerPureAC_separated_left
    apply ih
    have hz : Fin.castAdd 1 (0 : Fin (n+1))=(0 : Fin (n+1+1)) := by apply Fin.ext; rfl
    simpa only [hz] using hV

theorem schrodingerPureAC_finite_sum (n : ℕ) (V : Fin (n+1)→(ℝ→ᵇℝ))
    (hV : ∃ i,SchrodingerPureAC (V i)) : SchrodingerPureAC (summedPotential V) := by
  induction n with
  | zero =>
    rcases hV with ⟨i,hi⟩
    have hi0 : i=0 := by apply Fin.ext; omega
    exact schrodingerPureAC_summed_first 0 V (hi0 ▸ hi)
  | succ n ih =>
    apply (schrodingerPureAC_isometry_iff (splitCoordinates (n+1) 1) (summedPotential V)).mp
    rw [isometryPotential_summed_split]
    rcases hV with ⟨i,hi⟩
    revert hi
    refine Fin.lastCases ?_ ?_ i
    · intro hlast
      apply schrodingerPureAC_separated_right
      apply (schrodingerPureAC_isometry_iff singleCoordinate _).mp
      simp only [isometryPotential_summed_one]
      have hlastEq : Fin.natAdd (n+1) (0 : Fin 1)=Fin.last (n+1) := by apply Fin.ext; simp
      simpa only [hlastEq] using hlast
    · intro j hj
      apply schrodingerPureAC_separated_left
      exact ih _ ⟨j,hj⟩

#print axioms schrodingerSpectrum_finite_sum
#print axioms schrodingerPureAC_summed_first
#print axioms schrodingerPureAC_finite_sum

end Cantor.EuclideanTensor
