module

public import Cantor.EuclideanTensor.FiniteCoordinates
public import Cantor.AlmostPeriodic.Separated
public import Cantor.CoverAsymptotics.FiniteSumCovers

/-! # The paper's exact repeated-coordinate potential and its actual spectrum

These identities connect the exact u,…,u,w potential already used for the
Bohr AP and strict norm bounds to the proved actual finite-dimensional
Schrödinger tensor theorem. The final coordinate supplies actual pure AC.
-/

@[expose] public noncomputable section

namespace Cantor.MainAssembly

open Cantor.Operators Cantor.EuclideanTensor
open scoped BoundedContinuousFunction Pointwise BigOperators

theorem sum_fin_const_set (A : Set ℝ) (k : ℕ) :
    (∑ _i : Fin k, A)=Cantor.minkowskiCopies k A := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Fin.sum_univ_castSucc,ih]
    rfl

theorem summedPotential_eq_separatedCoordinateSum {d : ℕ} (V : Fin d→ℝ→ᵇℝ) :
    summedPotential V=Cantor.separatedCoordinateSum V := by
  ext x
  rw [summedPotential_apply,Cantor.separatedCoordinateSum_apply]

theorem repeatedSeparatedPotential_eq_summed (u w : ℝ→ᵇℝ) (k : ℕ) :
    Cantor.repeatedSeparatedPotential u w k=summedPotential (Fin.lastCases w (fun _ : Fin k => u)) :=
  (summedPotential_eq_separatedCoordinateSum _).symm

theorem schrodingerSpectrum_repeatedSeparatedPotential (u w : ℝ→ᵇℝ) (k : ℕ) :
    schrodingerSpectrum (Cantor.repeatedSeparatedPotential u w k)=
      Cantor.minkowskiCopies k (schrodingerSpectrum u)+schrodingerSpectrum w := by
  rw [repeatedSeparatedPotential_eq_summed,schrodingerSpectrum_finite_sum,
    Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc,Fin.lastCases_last,sum_fin_const_set]

theorem schrodingerPureAC_repeatedSeparatedPotential (u w : ℝ→ᵇℝ) (k : ℕ)
    (hw : SchrodingerPureAC w) : SchrodingerPureAC (Cantor.repeatedSeparatedPotential u w k) := by
  rw [repeatedSeparatedPotential_eq_summed]
  apply schrodingerPureAC_finite_sum
  exact ⟨Fin.last k,by simpa only [Fin.lastCases_last] using hw⟩

#print axioms sum_fin_const_set
#print axioms summedPotential_eq_separatedCoordinateSum
#print axioms repeatedSeparatedPotential_eq_summed
#print axioms schrodingerSpectrum_repeatedSeparatedPotential
#print axioms schrodingerPureAC_repeatedSeparatedPotential

end Cantor.MainAssembly
