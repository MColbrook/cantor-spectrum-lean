module

public import Cantor.Operators.PeriodicHillDomain
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! The genuine periodic H² eigenspace embeds by its actual classical
Cauchy data into ℂ². In particular every periodic eigenspace has dimension
at most two. The proof uses uniqueness for the actual Hill equation. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

local instance periodicMultiplicity_complexScalarSpace : NormedSpace ℂ ℂ :=
  InnerProductSpace.toNormedSpace

namespace Cantor.Operators

open TauCeti CircleSobolev

variable {T : ℝ} [Fact (0 < T)]

def periodicH2Eigenspace (V : C(AddCircle T, ℝ)) (energy : ℝ) :
    Submodule ℂ (CircleSobolev 2 ℂ) :=
  (periodicH2Operator V - (energy : ℂ) • inclusion zero_le_two).ker

theorem mem_periodicH2Eigenspace_iff (V : C(AddCircle T, ℝ)) (energy : ℝ)
    (a : CircleSobolev 2 ℂ) : a ∈ periodicH2Eigenspace V energy ↔
    periodicH2SchrodingerAction V a = (energy : ℂ) • inclusion zero_le_two a := by
  change periodicH2Operator V a - (energy : ℂ) • inclusion zero_le_two a = 0 ↔ _
  exact sub_eq_zero

/-- Actual value and actual first derivative at zero, as a complex linear map. -/
def periodicH2CauchyData : CircleSobolev 2 ℂ →ₗ[ℂ] ℂ × ℂ :=
  (((ContinuousMap.evalCLM ℂ (0 : AddCircle T)) ∘L
      toContinuousMap T (by norm_num : (1 : ℝ) / 2 < 2)).toLinearMap).prod
    (((ContinuousMap.evalCLM ℂ (0 : AddCircle T)) ∘L
      toContinuousMap T (by norm_num : (1 : ℝ) / 2 < 1) ∘L
        derivative T (by norm_num : (1 : ℝ) + 1 ≤ 2)).toLinearMap)

theorem periodicH2_eigenfunction_eq_zero_of_cauchy_zero (V : C(AddCircle T, ℝ))
    (energy : ℝ) (a : CircleSobolev 2 ℂ) (ha : a ∈ periodicH2Eigenspace V energy)
    (hc : periodicH2CauchyData (T := T) a = 0) : a = 0 := by
  let w : ℝ → ℂ := fun x => periodicH2Value (T := T) a x
  have hw : IsHillSolution (fun x : ℝ => -V x) (energy : ℂ) w :=
    periodicH2_eigenfunction_isHillSolution V energy a
      ((mem_periodicH2Eigenspace_iff V energy a).mp ha)
  have hv : w 0 = 0 := congrArg Prod.fst hc
  have hd : deriv w 0 = 0 := by
    rw [(periodicH2Value_hasDerivAt a 0).deriv]
    exact congrArg Prod.snd hc
  have hV : Continuous (fun x : ℝ => -V x) :=
    (V.continuous.comp (AddCircle.continuous_mk' T)).neg
  have hw0 : w = 0 := (hw.eq_zero_iff hV).mpr ⟨hv, hd⟩
  by_contra ha0
  exact periodicH2Value_lift_ne_zero a ha0 hw0

theorem periodicH2CauchyData_injective_eigenspace (V : C(AddCircle T, ℝ))
    (energy : ℝ) :
    Function.Injective
      ((periodicH2CauchyData (T := T)).comp (periodicH2Eigenspace V energy).subtype) := by
  intro a b hab
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply periodicH2_eigenfunction_eq_zero_of_cauchy_zero V energy (a.1 - b.1)
    ((periodicH2Eigenspace V energy).sub_mem a.2 b.2)
  rw [map_sub]
  exact sub_eq_zero.mpr hab

theorem periodicH2Eigenspace_finrank_le_two (V : C(AddCircle T, ℝ)) (energy : ℝ) :
    Module.finrank ℂ (periodicH2Eigenspace V energy) ≤ 2 := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (periodicH2CauchyData_injective_eigenspace V energy)
  simpa using h

end Cantor.Operators

#print axioms Cantor.Operators.periodicH2_eigenfunction_eq_zero_of_cauchy_zero
#print axioms Cantor.Operators.periodicH2Eigenspace_finrank_le_two
