module

public import Cantor.InverseSpectral.Realization.DivisorMotion
public import TauCeti.Analysis.ODE.Regularity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smoothness of the constructed physical finite-gap potential

The angular field is smooth because all gap and divisor denominators are
proved nonzero. Canonical Tau Ceti ODE regularity then upgrades the actual
constructed orbit to C-infinity. No smooth-solution hypothesis is added.
-/

@[expose] public section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Matrix MeasureTheory Set Filter
open scoped BigOperators ENNReal Real ContDiff

variable {N : ℕ} (D : FiniteGapData N)

@[fun_prop] theorem contDiff_node (j : Fin N) : ContDiff ℝ ∞ (D.node j) := by
  unfold node
  fun_prop

theorem contDiff_branchDenominator (j : Fin N) : ContDiff ℝ ∞ (D.branchDenominator j) := by
  unfold branchDenominator
  fun_prop

@[fun_prop] theorem contDiff_branchWeight (j : Fin N) : ContDiff ℝ ∞ (D.branchWeight j) :=
  ((D.contDiff_branchDenominator j).sqrt (fun t => (D.branchDenominator_pos j t).ne')).inv
    (fun t => (Real.sqrt_pos.mpr (D.branchDenominator_pos j t)).ne')

theorem contDiff_divisorDifference (j : Fin N) : ContDiff ℝ ∞ (fun theta => D.divisorDifference theta j) := by
  unfold divisorDifference
  fun_prop

theorem contDiff_angleVelocity : ContDiff ℝ ∞ D.angleVelocity := by
  apply contDiff_pi.mpr
  intro j
  exact contDiff_const.div
    (((D.contDiff_branchWeight j).comp (by fun_prop)).mul (D.contDiff_divisorDifference j))
    (fun theta => mul_ne_zero (D.branchWeight_pos j (theta j)).ne' (D.divisorDifference_ne_zero theta j))

theorem contDiff_angleOrbit : ContDiff ℝ ∞ D.angleOrbit := by
  simpa using TauCeti.contDiff_succ_of_hasDerivAt (n := (⊤ : ℕ∞)) (X := fun _ : ℝ => D.angleVelocity)
    (D.contDiff_angleVelocity.comp contDiff_snd) D.hasDerivAt_angleOrbit

theorem contDiff_divisor : ContDiff ℝ ∞ D.divisor := by
  apply contDiff_pi.mpr
  intro j
  exact (D.contDiff_node j).comp
    ((ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ).contDiff.comp D.contDiff_angleOrbit)

theorem contDiff_divisorTrace : ContDiff ℝ ∞ D.divisorTrace := by
  unfold divisorTrace
  fun_prop

theorem contDiff_physicalPotential :
    ContDiff ℝ ∞ (D.finiteTracePotential (physicalDirection N) : ℝ → ℝ) := by
  have heq : (D.finiteTracePotential (physicalDirection N) : ℝ → ℝ)=D.divisorTrace ∘ D.angleOrbit := by
    funext x
    rw [D.finiteTracePotential_apply]
    rfl
  rw [heq]
  exact D.contDiff_divisorTrace.comp D.contDiff_angleOrbit

#print axioms contDiff_node
#print axioms contDiff_branchDenominator
#print axioms contDiff_branchWeight
#print axioms contDiff_divisorDifference
#print axioms contDiff_angleVelocity
#print axioms contDiff_angleOrbit
#print axioms contDiff_divisor
#print axioms contDiff_divisorTrace
#print axioms contDiff_physicalPotential

end Cantor.InverseSpectral.Realization.FiniteGapData
