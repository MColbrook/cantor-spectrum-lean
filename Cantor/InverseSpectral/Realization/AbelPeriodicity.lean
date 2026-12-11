module

public import Cantor.InverseSpectral.Realization.FiniteAbelMap
public import Cantor.AlmostPeriodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Exact periods and bounded linear error of Abel primitives -/

@[expose] public section

namespace Cantor.InverseSpectral.Realization

open Matrix MeasureTheory Set Filter
open scoped BigOperators ENNReal Real

theorem periodic_primitive_sub_mean {g : ℝ → ℝ} (hg : Continuous g)
    {T : ℝ} (hT : 0<T) (hp : Function.Periodic g T) :
    Function.Periodic (fun t => (∫ s in (0 : ℝ)..t, g s)-
      ((∫ s in (0 : ℝ)..T, g s)/T)*t) T := by
  intro t
  dsimp only
  rw [hp.intervalIntegral_add_eq_add 0 t (fun a b => hg.intervalIntegrable a b), zero_add]
  field_simp [hT.ne']
  ring

theorem exists_bound_primitive_sub_mean {g : ℝ → ℝ} (hg : Continuous g)
    {T : ℝ} (hT : 0<T) (hp : Function.Periodic g T) :
    ∃ B : ℝ, 0≤B ∧ ∀ t, ‖(∫ s in (0 : ℝ)..t, g s)-
      ((∫ s in (0 : ℝ)..T, g s)/T)*t‖≤B := by
  have hc : Continuous (fun t => (∫ s in (0 : ℝ)..t, g s)-
      ((∫ s in (0 : ℝ)..T, g s)/T)*t) := by
    apply Continuous.sub
    · exact continuous_iff_continuousAt.mpr (fun t => (hg.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt)
    · fun_prop
  let b := Cantor.boundedOfContinuousPeriodic _ hc hT (periodic_primitive_sub_mean hg hT hp)
  exact ⟨‖b‖,norm_nonneg _,fun t => BoundedContinuousFunction.norm_coe_le_norm b t⟩

namespace FiniteGapData

variable {N : ℕ} (D : FiniteGapData N)

theorem periodic_node (j : Fin N) : Function.Periodic (D.node j) (2*Real.pi) := by
  intro theta
  simp [node, Real.cos_add_two_pi]

theorem periodic_branchWeight (j : Fin N) : Function.Periodic (D.branchWeight j) (2*Real.pi) := by
  intro theta
  simp only [branchWeight, branchDenominator, D.periodic_node j theta]

theorem periodic_momentDensity (i j : Fin N) : Function.Periodic (D.momentDensity i j) (2*Real.pi) := by
  intro theta
  simp only [momentDensity, D.periodic_node j theta, D.periodic_branchWeight j theta]

theorem periodMatrix_apply (i j : Fin N) :
    D.periodMatrix i j = ∫ s in (0 : ℝ)..(2*Real.pi), D.momentDensity i j s := by
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ)≤2*Real.pi)]
  rfl

theorem exists_bound_abel_primitive (i j : Fin N) :
    ∃ B : ℝ, 0≤B ∧ ∀ t, ‖(∫ s in (0 : ℝ)..t, D.momentDensity i j s)-
      (D.periodMatrix i j/(2*Real.pi))*t‖≤B := by
  rw [D.periodMatrix_apply]
  exact exists_bound_primitive_sub_mean (D.continuous_momentDensity i j)
    (by positivity) (D.periodic_momentDensity i j)

#print axioms periodic_node
#print axioms periodic_branchWeight
#print axioms periodic_momentDensity
#print axioms periodMatrix_apply
#print axioms exists_bound_abel_primitive

end FiniteGapData

#print axioms periodic_primitive_sub_mean
#print axioms exists_bound_primitive_sub_mean

end Cantor.InverseSpectral.Realization
