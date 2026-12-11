module

public import Cantor.InverseSpectral.Realization.AbelEquivariance
public import Cantor.InverseSpectral.Realization.TorusDescent

/-! # Constructed finite-gap trace potentials with actual Bohr AP

The continuous trace of the constructed inverse Abel map descends to the
actual finite torus. Its linear orbit gives a genuine bounded continuous
real potential, Bohr almost periodic in the strict supremum norm, with norm
at most the total gap length. The physical direction and the spectral
identification are separate subsequent assertions.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Matrix MeasureTheory Set Filter
open scoped BigOperators ENNReal Real BoundedContinuousFunction

variable {N : ℕ} (D : FiniteGapData N)

def periodEquiv : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ) :=
  (D.periodMatrix.toLinearEquiv'
    (Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr D.periodMatrix_det_pos.ne'))).toContinuousLinearEquiv

@[simp] theorem periodEquiv_apply (x : Fin N → ℝ) :
    D.periodEquiv x=D.periodMatrix.mulVec x := rfl

def periodTraceMap : C((Fin N → ℝ), ℝ) :=
  ⟨fun x => D.divisorTrace (D.abelHomeomorph.symm (D.periodEquiv x)),
    D.continuous_divisorTrace.comp (D.abelHomeomorph.symm.continuous.comp D.periodEquiv.continuous)⟩

theorem periodTraceMap_add_int (x : Fin N → ℝ) (n : Fin N → ℤ) :
    D.periodTraceMap (x+(fun j => (n j : ℝ)))=D.periodTraceMap x := by
  change D.divisorTrace (D.abelHomeomorph.symm (D.periodEquiv (x+(fun j => (n j : ℝ)))))=_
  rw [map_add]
  change D.divisorTrace (D.abelHomeomorph.symm (D.periodEquiv x+D.periodVector n))=_
  rw [D.abelInverse_add_periodVector, D.divisorTrace_add_anglePeriod]
  rfl

def traceObservable : C(FiniteTorus N, ℝ) :=
  descendIntegerPeriodic D.periodTraceMap D.periodTraceMap_add_int

@[simp] theorem traceObservable_projection (x : Fin N → ℝ) :
    D.traceObservable (torusProjection x)=D.divisorTrace (D.abelHomeomorph.symm (D.periodEquiv x)) :=
  descendIntegerPeriodic_projection _ _ x

/-- Actual bounded continuous inverse-Abel trace along a specified linear
direction. Any real direction is allowed, including the later physical one. -/
def finiteTracePotential (direction : Fin N → ℝ) : ℝ →ᵇ ℝ :=
  compactFlowPotential (finiteTorusFlow (D.periodEquiv.symm direction))
    (continuous_finiteTorusFlow _) (BoundedContinuousFunction.mkOfCompact D.traceObservable)

theorem finiteTracePotential_apply (direction : Fin N → ℝ) (x : ℝ) :
    D.finiteTracePotential direction x=D.divisorTrace (D.abelHomeomorph.symm (x • direction)) := by
  change D.traceObservable (torusProjection (fun j => (D.periodEquiv.symm direction) j*x))=_
  rw [D.traceObservable_projection]
  have heq : (fun j => (D.periodEquiv.symm direction) j*x)=x • D.periodEquiv.symm direction := by
    ext j
    simp [smul_eq_mul,mul_comm]
  rw [heq, map_smul, D.periodEquiv.apply_symm_apply]

theorem bohrAlmostPeriodic_finiteTracePotential (direction : Fin N → ℝ) :
    Cantor.BohrAlmostPeriodic (D.finiteTracePotential direction) :=
  bohrAlmostPeriodic_finiteTorusFlow _ _

theorem norm_finiteTracePotential_le (direction : Fin N → ℝ) :
    ‖D.finiteTracePotential direction‖≤∑ j : Fin N, (D.right j-D.left j) := by
  have hnonneg : 0≤∑ j : Fin N, (D.right j-D.left j) :=
    Finset.sum_nonneg (fun j _ => (sub_pos.mpr (D.width_pos j)).le)
  apply (BoundedContinuousFunction.norm_le hnonneg).mpr
  intro x
  rw [D.finiteTracePotential_apply, Real.norm_eq_abs]
  exact D.divisorTrace_abs_le _

#print axioms periodEquiv_apply
#print axioms periodTraceMap_add_int
#print axioms traceObservable_projection
#print axioms finiteTracePotential_apply
#print axioms bohrAlmostPeriodic_finiteTracePotential
#print axioms norm_finiteTracePotential_le

end Cantor.InverseSpectral.Realization.FiniteGapData
