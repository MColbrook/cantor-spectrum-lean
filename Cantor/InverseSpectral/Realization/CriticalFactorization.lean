module

public import Cantor.InverseSpectral.Realization.CriticalRoots
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Polynomial.Div

/-! # Exact factorization and uniqueness of finite critical roots -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Polynomial Set
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem criticalPolynomial_eq_prod :
    D.criticalPolynomial=∏j : Fin N, (X-C (D.criticalRoot j)) := by
  have hroot (j : Fin N) : X-C (D.criticalRoot j)∣D.criticalPolynomial :=
    (Polynomial.dvd_iff_isRoot).mpr (D.criticalRoot_eval j)
  have hcop : Pairwise (fun i j => IsCoprime
      (X-C (D.criticalRoot i)) (X-C (D.criticalRoot j))) :=
    pairwise_coprime_X_sub_C D.criticalRoot_strictMono.injective
  have hdiv := Fintype.prod_dvd_of_coprime hcop hroot
  have hm : (∏j : Fin N, (X-C (D.criticalRoot j))).Monic :=
    monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C (D.criticalRoot j))
  have hn : (∏j : Fin N, (X-C (D.criticalRoot j))).natDegree=N := by
    rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (D.criticalRoot j))]
    simp
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le hm D.criticalPolynomial_monic hdiv
  have hq : D.criticalPolynomial.natDegree=N :=
    Polynomial.natDegree_eq_of_degree_eq_some D.criticalPolynomial_degree
  rw [hq,hn]

theorem criticalPolynomial_eval_eq_prod (x : ℝ) :
    D.criticalPolynomial.eval x=∏j : Fin N, (x-D.criticalRoot j) := by
  rw [D.criticalPolynomial_eq_prod]
  simp [Polynomial.eval_prod]

theorem critical_root_unique (j : Fin N) {x : ℝ}
    (hx : x∈Ioo (D.left j) (D.right j)) (heval : D.criticalPolynomial.eval x=0) :
    x=D.criticalRoot j := by
  rw [D.criticalPolynomial_eval_eq_prod] at heval
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp heval
  have hxi : x=D.criticalRoot i := sub_eq_zero.mp hi
  by_cases hij : i=j
  · simpa [hij] using hxi
  · rcases lt_or_gt_of_ne hij with hlt|hgt
    · have h := (D.criticalRoot_mem i).2.trans (D.separated i j hlt)
      linarith [hx.1]
    · have h := (D.separated j i hgt).trans (D.criticalRoot_mem i).1
      linarith [hx.2]

theorem criticalPolynomial_ne_zero_off_gaps {x : ℝ}
    (hx : ∀j : Fin N, x∉Ioo (D.left j) (D.right j)) :
    D.criticalPolynomial.eval x≠0 := by
  rw [D.criticalPolynomial_eval_eq_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _ hz
  exact hx j ((sub_eq_zero.mp hz) ▸ D.criticalRoot_mem j)

#print axioms criticalPolynomial_eq_prod
#print axioms criticalPolynomial_eval_eq_prod
#print axioms critical_root_unique
#print axioms criticalPolynomial_ne_zero_off_gaps

end Cantor.InverseSpectral.Realization.FiniteGapData
