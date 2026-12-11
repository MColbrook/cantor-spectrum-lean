module

public import Cantor.Operators.PeriodicPerturbation

/-! Continuous real circle potentials lift to genuine bounded continuous
periodic real functions on the line, preserving every uniform norm exactly. -/

@[expose] public noncomputable section

namespace Cantor.Operators

open scoped BoundedContinuousFunction

variable {T : ℝ} [Fact (0 < T)]

def liftCirclePotential (V : C(AddCircle T, ℝ)) : ℝ →ᵇ ℝ :=
  (BoundedContinuousFunction.mkOfCompact V).compContinuous
    ⟨fun x : ℝ => (x : AddCircle T), AddCircle.continuous_mk' T⟩

@[simp] theorem liftCirclePotential_apply (V : C(AddCircle T, ℝ)) (x : ℝ) :
    liftCirclePotential V x = V (x : AddCircle T) := rfl

theorem liftCirclePotential_periodic (V : C(AddCircle T, ℝ)) :
    Function.Periodic (liftCirclePotential V : ℝ → ℝ) T := by
  intro x
  simp

theorem norm_liftCirclePotential (V : C(AddCircle T, ℝ)) : ‖liftCirclePotential V‖ = ‖V‖ := by
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg V)).mpr
    intro x
    exact V.norm_coe_le_norm (x : AddCircle T)
  · apply (ContinuousMap.norm_le V (norm_nonneg (liftCirclePotential V))).mpr
    intro x
    refine Quotient.inductionOn x fun y => ?_
    exact (liftCirclePotential V).norm_coe_le_norm y

theorem liftCirclePotential_add (V W : C(AddCircle T, ℝ)) :
    liftCirclePotential (V+W) = liftCirclePotential V + liftCirclePotential W := by ext x; rfl

theorem liftCirclePotential_real_smul (c : ℝ) (V : C(AddCircle T, ℝ)) :
    liftCirclePotential (c • V) = c • liftCirclePotential V := by ext x; rfl

theorem liftCirclePotential_sub (V W : C(AddCircle T, ℝ)) :
    liftCirclePotential (V-W) = liftCirclePotential V - liftCirclePotential W := by ext x; rfl

theorem norm_liftCirclePotential_sub (V W : C(AddCircle T, ℝ)) :
    ‖liftCirclePotential V - liftCirclePotential W‖ = ‖V-W‖ := by
  rw [← liftCirclePotential_sub, norm_liftCirclePotential]

theorem liftCirclePotential_eq_of_coe (V : C(AddCircle T, ℝ)) (W : ℝ →ᵇ ℝ)
    (h : ∀ x : ℝ, V (x : AddCircle T) = W x) : liftCirclePotential V = W :=
  BoundedContinuousFunction.ext h

end Cantor.Operators

#print axioms Cantor.Operators.norm_liftCirclePotential
#print axioms Cantor.Operators.liftCirclePotential_periodic
#print axioms Cantor.Operators.norm_liftCirclePotential_sub
