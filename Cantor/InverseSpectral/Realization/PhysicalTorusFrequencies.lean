module

public import Cantor.InverseSpectral.Realization.FinitePhysicalFrequencies
public import Cantor.InverseSpectral.Realization.DubrovinDirection

/-! # The actual inverse-Abel flow has the spectral slit frequencies

The proved bilinear identity identifies the physical vector after the
actual period-matrix inverse. A continuous sign change of torus
coordinates gives the positive slit-base frequencies, with no
nonresonance hypothesis.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open scoped BigOperators BoundedContinuousFunction

variable {N : ℕ} (D : FiniteGapData N)

theorem periodEquiv_symm_physicalDirection :
    D.periodEquiv.symm (physicalDirection N) =
      fun j => -(D.criticalGapSign j * D.finiteSlitBase j) / Real.pi := by
  apply D.periodEquiv.injective
  rw [D.periodEquiv.apply_symm_apply, D.periodEquiv_apply]
  ext i
  change physicalDirection N i =
    ∑ j : Fin N, D.periodMatrix i j * (-(D.criticalGapSign j * D.finiteSlitBase j) / Real.pi)
  have hsum : (∑ j : Fin N,
      D.periodMatrix i j * (-(D.criticalGapSign j * D.finiteSlitBase j) / Real.pi)) =
      -(∑ j : Fin N, D.periodMatrix i j * (D.criticalGapSign j * D.finiteSlitBase j)) / Real.pi := by
    calc
      _ = ∑ j : Fin N, -(D.periodMatrix i j *
          (D.criticalGapSign j * D.finiteSlitBase j)) / Real.pi := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [hsum, D.physical_frequency_period_identity]
  have hi : ((i : ℕ) = N-1) ↔ i.val+1=N := by omega
  simp only [physicalDirection, hi]
  split_ifs <;> field_simp <;> ring

theorem criticalGapSign_eq_one_or_neg_one (j : Fin N) :
    D.criticalGapSign j = 1 ∨ D.criticalGapSign j = -1 := by
  have h : (D.criticalGapSign j)^2 = (1:ℝ)^2 := by
    simpa using D.criticalGapSign_sq j
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

/-- Coordinate orientation matching the positive geometric slit bases. -/
def slitOrientation (t : FiniteTorus N) : FiniteTorus N :=
  fun j => if D.criticalGapSign j = 1 then -t j else t j

theorem continuous_slitOrientation : Continuous D.slitOrientation := by
  apply continuous_pi
  intro j
  by_cases hj : D.criticalGapSign j = 1
  · simpa only [slitOrientation, ite_eq_left hj] using! (continuous_apply j).neg
  · simpa only [slitOrientation, ite_eq_right hj] using! continuous_apply j

@[simp] theorem slitOrientation_involutive (t : FiniteTorus N) :
    D.slitOrientation (D.slitOrientation t) = t := by
  ext j
  by_cases hj : D.criticalGapSign j = 1 <;> simp [slitOrientation, hj]

def slitOrientationHomeomorph : FiniteTorus N ≃ₜ FiniteTorus N where
  toFun := D.slitOrientation
  invFun := D.slitOrientation
  left_inv := D.slitOrientation_involutive
  right_inv := D.slitOrientation_involutive
  continuous_toFun := D.continuous_slitOrientation
  continuous_invFun := D.continuous_slitOrientation

def positiveSlitTraceObservable : C(FiniteTorus N, ℝ) :=
  ⟨fun t => D.traceObservable (D.slitOrientation t),
    D.traceObservable.continuous.comp D.continuous_slitOrientation⟩

theorem slitOrientation_positiveSlitFlow (x : ℝ) :
    D.slitOrientation (finiteTorusFlow (fun j => D.finiteSlitBase j / Real.pi) x) =
      finiteTorusFlow (D.periodEquiv.symm (physicalDirection N)) x := by
  rw [D.periodEquiv_symm_physicalDirection]
  ext j
  rcases D.criticalGapSign_eq_one_or_neg_one j with hj | hj
  · simp [slitOrientation, finiteTorusFlow, hj, neg_mul, neg_div]
  · norm_num [slitOrientation, finiteTorusFlow, hj]

theorem finiteTracePotential_eq_positiveSlitFlow :
    D.finiteTracePotential (physicalDirection N) =
      compactFlowPotential (finiteTorusFlow (fun j => D.finiteSlitBase j / Real.pi))
        (continuous_finiteTorusFlow _)
        (BoundedContinuousFunction.mkOfCompact D.positiveSlitTraceObservable) := by
  ext x
  change D.traceObservable (finiteTorusFlow (D.periodEquiv.symm (physicalDirection N)) x) =
    D.traceObservable (D.slitOrientation (finiteTorusFlow (fun j => D.finiteSlitBase j / Real.pi) x))
  rw [D.slitOrientation_positiveSlitFlow]

#print axioms periodEquiv_symm_physicalDirection
#print axioms criticalGapSign_eq_one_or_neg_one
#print axioms continuous_slitOrientation
#print axioms slitOrientation_involutive
#print axioms slitOrientation_positiveSlitFlow
#print axioms finiteTracePotential_eq_positiveSlitFlow

end Cantor.InverseSpectral.Realization.FiniteGapData
