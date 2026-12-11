module

public import Cantor.Operators.PeriodicMultiplication

/-! Genuine L² classes of real continuous loops: exact Haar mean norm and
multiplication expectation identities, with injectivity of the class map. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

local instance realPeriodicClass_complexScalarSpace : NormedSpace ℂ ℂ :=
  InnerProductSpace.toNormedSpace

namespace Cantor.Operators

open TauCeti CircleSobolev MeasureTheory
open scoped InnerProductSpace

variable {T : ℝ} [Fact (0 < T)]

def realPeriodicClass (f : C(AddCircle T, ℝ)) : PeriodicL2 :=
  ofContinuousMap T (complexPeriodicPotential f)

theorem realPeriodicClass_injective : Function.Injective (realPeriodicClass (T := T)) := by
  intro f g h
  have heq := ofContinuousMap_injective T h
  ext x
  exact Complex.ofReal_injective (congrArg (fun F : C(AddCircle T, ℂ) => F x) heq)

theorem realPeriodicClass_zero : realPeriodicClass (T := T) 0 = 0 := by
  change ofContinuousMap T (complexPeriodicPotential 0) = 0
  have hz : complexPeriodicPotential (0 : C(AddCircle T, ℝ)) = 0 := by ext x; rfl
  rw [hz, map_zero]

theorem realPeriodicClass_ne_zero (f : C(AddCircle T, ℝ)) (hf : f ≠ 0) :
    realPeriodicClass f ≠ 0 := by
  intro h
  apply hf
  exact realPeriodicClass_injective (h.trans realPeriodicClass_zero.symm)

theorem norm_realPeriodicClass_sq (f : C(AddCircle T, ℝ)) :
    ‖realPeriodicClass f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂AddCircle.haarAddCircle := by
  rw [realPeriodicClass, norm_ofContinuousMap_sq]
  congr 1
  funext x
  simp [complexPeriodicPotential, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem realPeriodicClass_multiplication_expectation (V f : C(AddCircle T, ℝ)) :
    Complex.re ⟪periodicPotentialOp V (realPeriodicClass f), realPeriodicClass f⟫_ℂ =
      ∫ x, V x * (f x) ^ 2 ∂AddCircle.haarAddCircle := by
  change Complex.re ⟪periodicPotentialOp V (ofContinuousMap T (complexPeriodicPotential f)),
    ofContinuousMap T (complexPeriodicPotential f)⟫_ℂ = _
  rw [periodicPotentialOp_ofContinuousMap, ← RCLike.re_eq_complex_re, ← real_inner_eq_re_inner,
    real_inner_ofContinuousMap]
  congr 1
  funext x
  simp [complexPeriodicPotential, RCLike.inner_apply, Complex.mul_re]
  ring

end Cantor.Operators

#print axioms Cantor.Operators.realPeriodicClass_injective
#print axioms Cantor.Operators.norm_realPeriodicClass_sq
#print axioms Cantor.Operators.realPeriodicClass_multiplication_expectation
