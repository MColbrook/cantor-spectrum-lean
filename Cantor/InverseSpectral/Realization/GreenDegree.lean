module

public import Cantor.InverseSpectral.Realization.GreenDivisorRoots
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! # The two leading coefficients of the genuine Green error

We reuse Mathlib's monic polynomial coefficient and degree theorems. The
spatial coefficient derivation annihilates the leading coefficient `1`.
Choosing the trace coefficient cancels the other leading coefficient.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization

open Polynomial

instance : Nontrivial SmoothLine := ⟨⟨0,1,by
  intro h
  have h' := congrArg (evalTime 0) h
  simpa only [map_zero,map_one,zero_ne_one] using h'⟩⟩

theorem degree_sub_lt_of_monic_nextCoeff {R : Type*} [CommRing R] [Nontrivial R]
    {p q : R[X]} {n : ℕ} (hp : p.Monic) (hq : q.Monic)
    (hnp : p.natDegree=n+1) (hnq : q.natDegree=n+1)
    (hc : p.nextCoeff=q.nextCoeff) : (p-q).degree<n := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro k hk
  rw [coeff_sub]
  apply sub_eq_zero.mpr
  by_cases hkn : k=n
  · subst k
    simpa [nextCoeff,hnp,hnq] using hc
  by_cases hkn1 : k=n+1
  · subst k
    rw [← hnp,coeff_natDegree,hp.leadingCoeff,hnp,← hnq,coeff_natDegree,hq.leadingCoeff]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

theorem degree_mul_lt_of_le_of_lt {R : Type*} [Semiring R] {p q : R[X]} {a b : ℕ}
    (hp : p.degree≤a) (hq : q.degree<b) : (p*q).degree < (a+b : ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro k hk
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hij' : ij.1+ij.2=k := Finset.mem_antidiagonal.mp hij
  by_cases hi : a < ij.1
  · rw [(degree_le_iff_coeff_zero _ _).mp hp ij.1 (by exact_mod_cast hi),zero_mul]
  · rw [(degree_lt_iff_coeff_zero _ _).mp hq ij.2 (by omega),mul_zero]

theorem degree_coefficientDerivative_lt {p : SmoothLine[X]} {n : ℕ}
    (hp : p.Monic) (hn : p.natDegree=n) : (coefficientDerivative p).degree<n := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro k hk
  rw [coeff_coefficientDerivative]
  by_cases hkn : k=n
  · subst k
    rw [← hn,coeff_natDegree,hp.leadingCoeff]
    exact spatialDerivative.map_one_eq_zero
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),map_zero]

theorem degree_coefficientDerivative_le (p : SmoothLine[X]) :
    (coefficientDerivative p).degree≤p.degree := by
  apply (degree_le_iff_coeff_zero _ _).mpr
  intro k hk
  rw [coeff_coefficientDerivative,(degree_le_iff_coeff_zero _ _).mp le_rfl k hk,map_zero]

theorem degree_greenPolynomial_lt {F P : SmoothLine[X]} {n : ℕ}
    (hF : F.Monic) (hP : P.Monic) (hnF : F.natDegree=n) (hnP : P.natDegree=2*n+1) :
    (greenPolynomial F P (2*F.nextCoeff-P.nextCoeff)).degree < (2*n : ℕ) := by
  let q : SmoothLine := 2*F.nextCoeff-P.nextCoeff
  let Q : SmoothLine[X] := (X-C q)*F^2
  have hQ : Q.Monic := (monic_X_sub_C q).mul (hF.pow 2)
  have hnQ : Q.natDegree=2*n+1 := by
    rw [(monic_X_sub_C q).natDegree_mul (hF.pow 2),natDegree_X_sub_C,hF.natDegree_pow,hnF]
    omega
  have hc : Q.nextCoeff=P.nextCoeff := by
    rw [(monic_X_sub_C q).nextCoeff_mul (hF.pow 2),nextCoeff_X_sub_C,hF.nextCoeff_pow]
    simp only [q,two_smul]
    ring
  have hQP : (Q-P).degree < (2*n : ℕ) :=
    degree_sub_lt_of_monic_nextCoeff hQ hP hnQ hnP hc
  have hd : (coefficientDerivative F).degree<n := degree_coefficientDerivative_lt hF hnF
  have hdd : (coefficientDerivative (coefficientDerivative F)).degree<n :=
    lt_of_le_of_lt (degree_coefficientDerivative_le _) hd
  have hFle : F.degree≤n := by rw [degree_eq_natDegree hF.ne_zero,hnF]
  have hA : (F*coefficientDerivative (coefficientDerivative F)).degree < (2*n : ℕ) := by
    simpa only [two_mul] using degree_mul_lt_of_le_of_lt hFle hdd
  have hB : ((coefficientDerivative F)^2).degree < (2*n : ℕ) := by
    rw [pow_two]
    simpa only [two_mul] using degree_mul_lt_of_le_of_lt hd.le hd
  have h2 : (2*(F*coefficientDerivative (coefficientDerivative F))).degree < (2*n : ℕ) := by
    simpa using degree_mul_lt_of_le_of_lt (p:=(2:SmoothLine[X]))
      (a:=0) (by exact degree_C_le) hA
  have h4 : (4*(Q-P)).degree < (2*n : ℕ) := by
    simpa using degree_mul_lt_of_le_of_lt (p:=(4:SmoothLine[X]))
      (a:=0) (by exact degree_C_le) hQP
  have hid : greenPolynomial F P q=
      2*(F*coefficientDerivative (coefficientDerivative F))-(coefficientDerivative F)^2+4*(Q-P) := by
    dsimp [greenPolynomial,Q]
    ring
  rw [show (2*F.nextCoeff-P.nextCoeff)=q from rfl,hid]
  exact lt_of_le_of_lt (degree_add_le _ _) (max_lt
    (lt_of_le_of_lt (degree_sub_le _ _) (max_lt h2 hB)) h4)

#print axioms degree_sub_lt_of_monic_nextCoeff
#print axioms degree_mul_lt_of_le_of_lt
#print axioms degree_coefficientDerivative_lt
#print axioms degree_coefficientDerivative_le
#print axioms degree_greenPolynomial_lt

end Cantor.InverseSpectral.Realization
