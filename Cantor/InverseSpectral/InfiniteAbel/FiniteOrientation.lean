module

public import Cantor.InverseSpectral.InfiniteAbel.ReflectedPeriods
public import Cantor.InverseSpectral.InfiniteAbel.FiniteTorusMap
public import Cantor.InverseSpectral.Realization.PhysicalTorusFrequencies

/-! # Exact source and target orientations of the finite intrinsic Abel map

The genuine moment density is even, so its actual primitive is odd.
Consequently a source sheet sign factors through the actual primitive
and inverse period map. The same coordinate involution acts on real,
angle and unit-character tori. All signs are the actual finite critical
gap signs; no orientation correspondence is supplied as a premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory
open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem momentDensity_neg (i j : Fin N) (t : ℝ) :
    D.momentDensity i j (-t) = D.momentDensity i j t := by
  simp only [momentDensity,branchWeight,branchDenominator,node,Real.cos_neg]

theorem firstKindMomentPrimitive_neg (j : Fin N) (t : ℝ) :
    D.firstKindMomentPrimitive j (-t) = -D.firstKindMomentPrimitive j t := by
  ext i
  have h := intervalIntegral.integral_comp_neg (D.momentDensity i j) (a:=0) (b:=t)
  simp only [D.momentDensity_neg,neg_zero] at h
  change (∫s in (0:ℝ)..(-t),D.momentDensity i j s) =
    -(∫s in (0:ℝ)..t,D.momentDensity i j s)
  rw [intervalIntegral.integral_symm (f:=D.momentDensity i j) 0 (-t)] at h
  linarith

theorem firstKindMomentPrimitive_sign (j : Fin N) (t : ℝ) :
    D.firstKindMomentPrimitive j (D.criticalGapSign j*t) =
      D.criticalGapSign j • D.firstKindMomentPrimitive j t := by
  rcases D.criticalGapSign_eq_one_or_neg_one j with hj | hj
  · simp only [hj,one_mul,one_smul]
  · simp only [hj,neg_one_mul,D.firstKindMomentPrimitive_neg,neg_one_smul]

def intrinsicSign {A : Type*} [Neg A] (t : Fin N → A) : Fin N → A :=
  fun j => if D.criticalGapSign j = 1 then t j else -t j

theorem intrinsicSign_involutive {A : Type*} [InvolutiveNeg A] (t : Fin N → A) :
    D.intrinsicSign (D.intrinsicSign t) = t := by
  ext j
  by_cases hj : D.criticalGapSign j = 1 <;> simp only [intrinsicSign,hj,if_true,if_false,neg_neg]

theorem continuous_intrinsicSign {A : Type*} [TopologicalSpace A] [Neg A] [ContinuousNeg A] :
    Continuous (D.intrinsicSign (A:=A)) := by
  apply continuous_pi
  intro j
  by_cases hj : D.criticalGapSign j = 1
  · simpa only [intrinsicSign,if_pos hj] using! (continuous_apply j : Continuous (fun t : Fin N → A => t j))
  · simpa only [intrinsicSign,if_neg hj] using! (continuous_apply j : Continuous (fun t : Fin N → A => t j)).neg

def intrinsicSignHomeomorph {A : Type*} [TopologicalSpace A] [InvolutiveNeg A] [ContinuousNeg A] :
    (Fin N → A) ≃ₜ (Fin N → A) where
  toFun := D.intrinsicSign
  invFun := D.intrinsicSign
  left_inv := D.intrinsicSign_involutive
  right_inv := D.intrinsicSign_involutive
  continuous_toFun := D.continuous_intrinsicSign
  continuous_invFun := D.continuous_intrinsicSign

theorem intrinsicSign_real (t : Fin N → ℝ) :
    D.intrinsicSign t = fun j => D.criticalGapSign j*t j := by
  ext j
  rcases D.criticalGapSign_eq_one_or_neg_one j with hj | hj <;> norm_num [intrinsicSign,hj]

theorem intrinsicSign_torusProjection (t : Fin N → ℝ) :
    D.intrinsicSign (torusProjection t) = torusProjection (fun j => D.criticalGapSign j*t j) := by
  ext j
  rcases D.criticalGapSign_eq_one_or_neg_one j with hj | hj <;> norm_num [intrinsicSign,torusProjection,hj]

theorem intrinsicSign_angles (t : Fin N → ℝ) :
    D.intrinsicSign (fun j => (t j:Real.Angle)) =
      fun j => (D.criticalGapSign j*t j:Real.Angle) := by
  ext j
  rcases D.criticalGapSign_eq_one_or_neg_one j with hj | hj <;> norm_num [intrinsicSign,hj]

theorem signed_abelMap_period_component (t : Fin N → ℝ) (k : Fin N) :
    (D.periodEquiv.symm (D.abelMap (fun j => D.criticalGapSign j*t j))) k =
      ∑j : Fin N,D.criticalGapSign j*(D.periodEquiv.symm (D.firstKindMomentPrimitive j (t j))) k := by
  have heq : D.abelMap (fun j => D.criticalGapSign j*t j) =
      ∑j : Fin N,D.criticalGapSign j • D.firstKindMomentPrimitive j (t j) := by
    ext i
    simp only [abelMap,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    exact congrFun (D.firstKindMomentPrimitive_sign j (t j)) i
  rw [heq,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

#print axioms momentDensity_neg
#print axioms firstKindMomentPrimitive_neg
#print axioms firstKindMomentPrimitive_sign
#print axioms intrinsicSign_involutive
#print axioms continuous_intrinsicSign
#print axioms intrinsicSignHomeomorph
#print axioms intrinsicSign_real
#print axioms intrinsicSign_torusProjection
#print axioms intrinsicSign_angles
#print axioms signed_abelMap_period_component

end Cantor.InverseSpectral.Realization.FiniteGapData
