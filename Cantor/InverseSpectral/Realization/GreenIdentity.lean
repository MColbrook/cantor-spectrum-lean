module

public import Cantor.InverseSpectral.Realization.GreenDegree
public import Mathlib.RingTheory.Coprime.Lemmas

/-! # The finite-gap Green identity, proved by double roots and degree

Distinct moving divisors give pairwise coprime squared linear factors.
Mathlib's root multiplicity and monic degree theorems then force the actual
Green error to vanish. The proof includes zero gaps and endpoint divisors.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization

open Polynomial
open scoped BigOperators

theorem eq_zero_of_double_roots {K : Type*} [Field K] {N : ℕ}
    (mu : Fin N → K) (hmu : Function.Injective mu) (p : K[X])
    (hp : p.degree < (2*N : ℕ)) (hroot : ∀j, p.eval (mu j)=0)
    (hder : ∀j, p.derivative.eval (mu j)=0) : p=0 := by
  by_contra hp0
  have hdiv : ∀j, (X-C (mu j))^2 ∣ p := by
    intro j
    apply (le_rootMultiplicity_iff hp0).mp
    exact (one_lt_rootMultiplicity_iff_isRoot hp0).mpr ⟨hroot j,hder j⟩
  have hcop : Pairwise (fun i j => IsCoprime ((X-C (mu i))^2) ((X-C (mu j))^2)) := by
    intro i j hij
    exact (pairwise_coprime_X_sub_C hmu hij).pow
  have hprod := Fintype.prod_dvd_of_coprime hcop hdiv
  have hm : (∏j : Fin N, (X-C (mu j))^2).Monic :=
    monic_prod_of_monic _ _ (fun j _ => (monic_X_sub_C (mu j)).pow 2)
  have hn : (∏j : Fin N, (X-C (mu j))^2).natDegree=2*N := by
    rw [natDegree_prod_of_monic _ _ (fun j _ => (monic_X_sub_C (mu j)).pow 2)]
    simp [(monic_X_sub_C _).natDegree_pow]
    omega
  exact hm.not_dvd_of_degree_lt hp0 (by rw [degree_eq_natDegree hm.ne_zero,hn];exact hp) hprod

namespace FiniteGapData

variable {N : ℕ} (D : FiniteGapData N)

theorem divisorPolynomial_monic : D.divisorPolynomial.Monic :=
  monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C (D.smoothDivisor j))

theorem divisorPolynomial_natDegree : D.divisorPolynomial.natDegree=N := by
  rw [divisorPolynomial,natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (D.smoothDivisor j))]
  simp

theorem realCurvePolynomial_monic : D.realCurvePolynomial.Monic :=
  monic_X.mul (monic_prod_of_monic _ _ (fun j _ =>
    (monic_X_sub_C (D.left j)).mul (monic_X_sub_C (D.right j))))

theorem realCurvePolynomial_natDegree : D.realCurvePolynomial.natDegree=2*N+1 := by
  rw [realCurvePolynomial,monic_X.natDegree_mul
    (monic_prod_of_monic _ _ (fun j _ =>
      (monic_X_sub_C (D.left j)).mul (monic_X_sub_C (D.right j))))]
  rw [natDegree_prod_of_monic _ _ (fun j _ =>
    (monic_X_sub_C (D.left j)).mul (monic_X_sub_C (D.right j)))]
  simp_rw [(monic_X_sub_C _).natDegree_mul (monic_X_sub_C _),natDegree_X_sub_C]
  simp
  omega

theorem curvePolynomial_monic : D.curvePolynomial.Monic :=
  D.realCurvePolynomial_monic.map _

theorem curvePolynomial_natDegree : D.curvePolynomial.natDegree=2*N+1 := by
  rw [curvePolynomial,D.realCurvePolynomial_monic.natDegree_map,D.realCurvePolynomial_natDegree]

def smoothTrace : SmoothLine := 2*D.divisorPolynomial.nextCoeff-D.curvePolynomial.nextCoeff

theorem greenPolynomial_eq_zero :
    greenPolynomial D.divisorPolynomial D.curvePolynomial D.smoothTrace=0 := by
  have hd := degree_greenPolynomial_lt D.divisorPolynomial_monic D.curvePolynomial_monic
    D.divisorPolynomial_natDegree D.curvePolynomial_natDegree
  apply Polynomial.ext
  intro k
  apply ContMDiffMap.ext
  intro x
  have he : atTime x (greenPolynomial D.divisorPolynomial D.curvePolynomial D.smoothTrace)=0 := by
    apply eq_zero_of_double_roots (D.divisor x)
      (D.nodes_strictMono (D.angleOrbit x)).injective
    · exact lt_of_le_of_lt degree_map_le hd
    · exact D.atTime_greenPolynomial_eval_divisor D.smoothTrace x
    · exact D.atTime_derivative_greenPolynomial_eval_divisor D.smoothTrace x
  have hc := congrArg (fun p : ℝ[X] => p.coeff k) he
  simpa using hc

#print axioms divisorPolynomial_monic
#print axioms divisorPolynomial_natDegree
#print axioms realCurvePolynomial_monic
#print axioms realCurvePolynomial_natDegree
#print axioms curvePolynomial_monic
#print axioms curvePolynomial_natDegree
#print axioms greenPolynomial_eq_zero

end FiniteGapData

#print axioms eq_zero_of_double_roots

end Cantor.InverseSpectral.Realization
