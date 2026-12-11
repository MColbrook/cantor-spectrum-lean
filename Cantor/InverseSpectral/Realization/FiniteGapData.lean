module

public import Cantor.InverseSpectral.Realization.AbelMoments
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Actual finite-gap divisor coordinates and Abel period matrix

Cosine coordinates start at the lower endpoint of every gap. The weight is
the positive branch weight after cancellation of the two endpoint factors in
the hyperelliptic differential. The period matrix is defined by the actual
integrals, and its strictly positive determinant is proved.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization

open Matrix MeasureTheory Set Filter
open scoped BigOperators ENNReal Real

structure FiniteGapData (N : ℕ) where
  left : Fin N → ℝ
  right : Fin N → ℝ
  left_pos : ∀ j, 0<left j
  width_pos : ∀ j, left j<right j
  separated : ∀ i j, i<j → right i<left j

namespace FiniteGapData

variable {N : ℕ} (D : FiniteGapData N)

def node (j : Fin N) (theta : ℝ) : ℝ :=
  D.left j+(D.right j-D.left j)*(1-Real.cos theta)/2

theorem node_mem_Icc (j : Fin N) (theta : ℝ) :
    D.node j theta∈Icc (D.left j) (D.right j) := by
  have hw := D.width_pos j
  have hcos0 := Real.neg_one_le_cos theta
  have hcos1 := Real.cos_le_one theta
  dsimp [node]
  constructor <;> nlinarith

@[simp] theorem node_zero (j : Fin N) : D.node j 0=D.left j := by simp [node]

@[fun_prop] theorem continuous_node (j : Fin N) : Continuous (D.node j) := by
  unfold node
  fun_prop

theorem nodes_strictMono (theta : Fin N → ℝ) : StrictMono (fun j => D.node j (theta j)) := by
  intro i j hij
  exact (D.node_mem_Icc i (theta i)).2.trans_lt
    ((D.separated i j hij).trans_le (D.node_mem_Icc j (theta j)).1)

def branchDenominator (j : Fin N) (theta : ℝ) : ℝ :=
  D.node j theta*∏ k∈Finset.univ.erase j,
    (D.node j theta-D.left k)*(D.node j theta-D.right k)

theorem branchDenominator_pos (j : Fin N) (theta : ℝ) :
    0<D.branchDenominator j theta := by
  apply mul_pos ((D.left_pos j).trans_le (D.node_mem_Icc j theta).1)
  apply Finset.prod_pos
  intro k hk
  have hkj : k≠j := (Finset.mem_erase.mp hk).1
  rcases lt_or_gt_of_ne hkj with hlt | hgt
  · have hb := (D.separated k j hlt).trans_le (D.node_mem_Icc j theta).1
    exact mul_pos (sub_pos.mpr ((D.width_pos k).trans hb)) (sub_pos.mpr hb)
  · have ha := (D.node_mem_Icc j theta).2.trans_lt (D.separated j k hgt)
    exact mul_pos_of_neg_of_neg (sub_neg.mpr ha) (sub_neg.mpr (ha.trans (D.width_pos k)))

theorem continuous_branchDenominator (j : Fin N) : Continuous (D.branchDenominator j) := by
  unfold branchDenominator
  fun_prop

def branchWeight (j : Fin N) (theta : ℝ) : ℝ :=
  (Real.sqrt (D.branchDenominator j theta))⁻¹

theorem branchWeight_pos (j : Fin N) (theta : ℝ) : 0<D.branchWeight j theta :=
  inv_pos.mpr (Real.sqrt_pos.mpr (D.branchDenominator_pos j theta))

theorem continuous_branchWeight (j : Fin N) : Continuous (D.branchWeight j) :=
  (Real.continuous_sqrt.comp (D.continuous_branchDenominator j)).inv₀
    (fun theta => (Real.sqrt_pos.mpr (D.branchDenominator_pos j theta)).ne')

def periodMatrix : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => ∫ theta in Ioc 0 (2*Real.pi),
    D.node j theta^(i : ℕ)*D.branchWeight j theta

/-- Nonsingularity of the actual finite-gap Abel period matrix; no abstract
period or Jacobi-inversion hypothesis is introduced. -/
theorem periodMatrix_det_pos : 0<D.periodMatrix.det := by
  apply det_moment_matrix_pos
    (nu := fun _ : Fin N => volume.restrict (Ioc 0 (2*Real.pi)))
    (node := D.node) (weight := D.branchWeight)
  · intro j
    simp only [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])
  · exact D.nodes_strictMono
  · exact D.branchWeight_pos
  · intro i j
    exact ((D.continuous_node j).pow (i : ℕ) |>.mul (D.continuous_branchWeight j)).integrableOn_Ioc

#print axioms node_mem_Icc
#print axioms node_zero
#print axioms continuous_node
#print axioms nodes_strictMono
#print axioms branchDenominator_pos
#print axioms continuous_branchDenominator
#print axioms branchWeight_pos
#print axioms continuous_branchWeight
#print axioms periodMatrix_det_pos

end FiniteGapData

end Cantor.InverseSpectral.Realization
