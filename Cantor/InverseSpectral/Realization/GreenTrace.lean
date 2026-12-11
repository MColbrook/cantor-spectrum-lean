module

public import Cantor.InverseSpectral.Realization.GreenIdentity

/-! # The Green coefficient is the actual inverse-Abel trace potential

Mathlib's monic Vieta formula identifies the coefficient used for degree
cancellation with the previously constructed smooth Bohr AP potential.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Polynomial
open scoped BigOperators ContDiff Manifold

variable {N : ℕ} (D : FiniteGapData N)

theorem divisorPolynomial_nextCoeff :
    D.divisorPolynomial.nextCoeff = -∑j : Fin N, D.smoothDivisor j := by
  exact prod_X_sub_C_nextCoeff _

theorem realCurvePolynomial_nextCoeff :
    D.realCurvePolynomial.nextCoeff = -∑j : Fin N, (D.left j+D.right j) := by
  rw [realCurvePolynomial,monic_X.nextCoeff_mul
    (monic_prod_of_monic _ _ (fun j _ =>
      (monic_X_sub_C (D.left j)).mul (monic_X_sub_C (D.right j))))]
  have hX : (X : ℝ[X]).nextCoeff=0 := by simp [nextCoeff]
  rw [hX]
  rw [Monic.nextCoeff_prod _ _ (fun j _ =>
    (monic_X_sub_C (D.left j)).mul (monic_X_sub_C (D.right j)))]
  simp_rw [(monic_X_sub_C _).nextCoeff_mul (monic_X_sub_C _),nextCoeff_X_sub_C]
  simp only [zero_add,← Finset.sum_neg_distrib]
  congr 1
  funext j
  ring

theorem curvePolynomial_nextCoeff :
    D.curvePolynomial.nextCoeff = algebraMap ℝ SmoothLine D.realCurvePolynomial.nextCoeff := by
  apply nextCoeff_map_of_leadingCoeff_ne_zero
  rw [D.realCurvePolynomial_monic.leadingCoeff,map_one]
  exact one_ne_zero

theorem smoothTrace_apply (x : ℝ) :
    D.smoothTrace x=D.finiteTracePotential (physicalDirection N) x := by
  rw [smoothTrace,D.divisorPolynomial_nextCoeff,D.curvePolynomial_nextCoeff,
    D.realCurvePolynomial_nextCoeff]
  rw [D.finiteTracePotential_apply]
  change (2*(-∑j : Fin N, D.smoothDivisor j) -
      algebraMap ℝ SmoothLine (-∑j : Fin N, (D.left j+D.right j))) x =
    ∑j : Fin N, (D.left j+D.right j-2*D.divisor x j)
  rw [← evalTime_apply x _]
  simp only [map_sub,map_mul,map_ofNat,map_neg,map_sum,evalTime_apply,smoothDivisor_apply]
  change 2*(-∑j : Fin N, D.divisor x j)-(-∑j : Fin N, (D.left j+D.right j)) =
    ∑j : Fin N, (D.left j+D.right j-2*D.divisor x j)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem smoothTrace_eq_physicalPotential :
    (D.smoothTrace : ℝ → ℝ)=D.finiteTracePotential (physicalDirection N) :=
  funext D.smoothTrace_apply

/-- Exact polynomial Green identity for the actual constructed potential. -/
theorem green_identity :
    2*D.divisorPolynomial*coefficientDerivative (coefficientDerivative D.divisorPolynomial)-
      (coefficientDerivative D.divisorPolynomial)^2-
      4*(C D.smoothTrace-X)*D.divisorPolynomial^2=4*D.curvePolynomial := by
  have h := D.greenPolynomial_eq_zero
  unfold greenPolynomial at h
  exact sub_eq_zero.mp h

#print axioms divisorPolynomial_nextCoeff
#print axioms realCurvePolynomial_nextCoeff
#print axioms curvePolynomial_nextCoeff
#print axioms smoothTrace_apply
#print axioms smoothTrace_eq_physicalPotential
#print axioms green_identity

end Cantor.InverseSpectral.Realization.FiniteGapData
