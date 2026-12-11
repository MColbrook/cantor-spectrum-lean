module

public import Cantor.InverseSpectral.Realization.FiniteTracePotential
public import Mathlib.LinearAlgebra.Lagrange

/-! # The physical Abel direction and the actual divisor velocity

The Lagrange coefficient identity is reused with attribution to Mathlib.
It identifies the weighted Vandermonde image of the constructed Dubrovin
angular velocity with the constant physical Abel direction.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Matrix MeasureTheory Set Filter Polynomial
open scoped BigOperators ENNReal Real

variable {N : ℕ} (D : FiniteGapData N)

def physicalDirection (N : ℕ) : Fin N → ℝ := fun i => if (i : ℕ)=N-1 then -2 else 0

def divisorDifference (theta : Fin N → ℝ) (j : Fin N) : ℝ :=
  ∏ k∈Finset.univ.erase j, (D.node j (theta j)-D.node k (theta k))

theorem divisorDifference_ne_zero (theta : Fin N → ℝ) (j : Fin N) :
    D.divisorDifference theta j≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  apply sub_ne_zero.mpr
  exact fun h => (Finset.mem_erase.mp hk).1 ((D.nodes_strictMono theta).injective h).symm

def angleVelocity (theta : Fin N → ℝ) : Fin N → ℝ := fun j =>
  -2/(D.branchWeight j (theta j)*D.divisorDifference theta j)

theorem lagrange_moment_identity (theta : Fin N → ℝ) (i : Fin N) :
    (∑ j : Fin N, D.node j (theta j)^(i : ℕ)/D.divisorDifference theta j) =
      if (i : ℕ)=N-1 then 1 else 0 := by
  have hdeg : (X^(i : ℕ) : ℝ[X]).degree < (Finset.univ : Finset (Fin N)).card := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast i.isLt
  have h := Lagrange.coeff_eq_sum (s := Finset.univ) (v := fun j => D.node j (theta j))
    (D.nodes_strictMono theta).injective.injOn hdeg
  simpa only [Finset.card_univ, Fintype.card_fin, Polynomial.coeff_X_pow,
    Polynomial.eval_pow, Polynomial.eval_X, divisorDifference, eq_comm] using h.symm

theorem abelJacobian_mul_angleVelocity (theta : Fin N → ℝ) :
    (D.abelJacobian theta).mulVec (D.angleVelocity theta)=physicalDirection N := by
  ext i
  change (∑ j : Fin N, D.momentDensity i j (theta j)*D.angleVelocity theta j)=physicalDirection N i
  have hterm (j : Fin N) : D.momentDensity i j (theta j)*D.angleVelocity theta j =
      -2*(D.node j (theta j)^(i : ℕ)/D.divisorDifference theta j) := by
    dsimp [momentDensity,angleVelocity]
    field_simp [(D.branchWeight_pos j (theta j)).ne',D.divisorDifference_ne_zero theta j]
  simp_rw [hterm]
  rw [← Finset.mul_sum, D.lagrange_moment_identity]
  simp only [physicalDirection]
  split_ifs <;> ring

def angleOrbit (x : ℝ) : Fin N → ℝ :=
  D.abelHomeomorph.symm (x • physicalDirection N)

theorem hasDerivAt_angleOrbit (x : ℝ) :
    HasDerivAt D.angleOrbit (D.angleVelocity (D.angleOrbit x)) x := by
  let theta := D.angleOrbit x
  have hA : HasStrictFDerivAt D.abelMap
      (D.abelJacobianEquiv theta : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) theta := by
    rw [D.abelJacobianEquiv_eq_differential]
    exact D.hasStrictFDerivAt_abelMap theta
  have hInv := hA.to_local_left_inverse
    (Eventually.of_forall (fun t => D.inverse_abelMap t))
  have hAvalue : D.abelMap theta=x • physicalDirection N := D.abelMap_inverse _
  rw [hAvalue] at hInv
  have hlin : HasDerivAt (fun y : ℝ => y • physicalDirection N) (physicalDirection N) x := by
    simpa using (hasDerivAt_id x).smul_const (physicalDirection N)
  have h := hInv.hasFDerivAt.comp_hasDerivAt x hlin
  have hv : (D.abelJacobianEquiv theta).symm (physicalDirection N)=D.angleVelocity theta := by
    apply (D.abelJacobianEquiv theta).injective
    rw [(D.abelJacobianEquiv theta).apply_symm_apply]
    change physicalDirection N=(D.abelJacobian theta).mulVec (D.angleVelocity theta)
    exact (D.abelJacobian_mul_angleVelocity theta).symm
  convert h using 1 <;> first | rfl | exact hv.symm

#print axioms divisorDifference_ne_zero
#print axioms lagrange_moment_identity
#print axioms abelJacobian_mul_angleVelocity
#print axioms hasDerivAt_angleOrbit

end Cantor.InverseSpectral.Realization.FiniteGapData
