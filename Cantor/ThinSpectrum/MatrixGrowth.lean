module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The actual two-dimensional matrix growth step

These lemmas prove the conjugacy-norm argument used in Damanik–Fillman–Lukic's
periodic approximation proof. The norm is explicitly the genuine Frobenius
(Hilbert–Schmidt) norm of a real 2×2 matrix, identified with Mathlib's norm.
Using this norm avoids an unproved singular-value decomposition. Left
rotation invariance and the determinant-one inverse identity give the same
growth conclusion. No Floquet or spectral realization is assumed proved by
these matrix lemmas.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Matrix
open scoped Matrix.Norms.Frobenius

abbrev Matrix2 := Matrix (Fin 2) (Fin 2) ℝ

/-- The squared Hilbert–Schmidt norm, written in the four actual entries. -/
def hsSq (A : Matrix2) : ℝ :=
  (A 0 0)^2+(A 0 1)^2+(A 1 0)^2+(A 1 1)^2

/-- The genuine Hilbert–Schmidt norm of a 2×2 real matrix. -/
def hsNorm (A : Matrix2) : ℝ := Real.sqrt (hsSq A)

theorem hsSq_nonneg (A : Matrix2) : 0 ≤ hsSq A := by
  dsimp [hsSq]
  positivity

theorem hsNorm_nonneg (A : Matrix2) : 0 ≤ hsNorm A := Real.sqrt_nonneg _

theorem hsNorm_eq_frobenius_norm (A : Matrix2) : hsNorm A=‖A‖ := by
  unfold hsNorm
  rw [Real.sqrt_eq_rpow,Matrix.frobenius_norm_def]
  congr 1
  simp [hsSq,Fin.sum_univ_two,sq_abs,add_assoc]

theorem hsNorm_mul_le (A B : Matrix2) : hsNorm (A*B) ≤ hsNorm A*hsNorm B := by
  simpa only [hsNorm_eq_frobenius_norm] using Matrix.frobenius_norm_mul A B

/-- For determinant-one real 2×2 matrices, taking the genuine inverse
preserves the Hilbert–Schmidt norm. -/
theorem hsSq_inv {A : Matrix2} (hdet : A.det=1) : hsSq A⁻¹=hsSq A := by
  rw [Matrix.inv_def,hdet,Ring.inverse_one,one_smul,Matrix.adjugate_fin_two]
  simp [hsSq]
  ring

theorem hsNorm_inv {A : Matrix2} (hdet : A.det=1) : hsNorm A⁻¹=hsNorm A :=
  congrArg Real.sqrt (hsSq_inv hdet)

/-- The usual rotation matrix for real cosine/sine coordinates. -/
def rotation (a b : ℝ) : Matrix2 := !![a,-b;b,a]

theorem hsSq_rotation_mul (a b : ℝ) (A : Matrix2) :
    hsSq (rotation a b*A)=(a^2+b^2)*hsSq A := by
  simp [hsSq,rotation,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem hsNorm_rotation_mul {a b : ℝ} (hunit : a^2+b^2=1) (A : Matrix2) :
    hsNorm (rotation a b*A)=hsNorm A := by
  unfold hsNorm
  rw [hsSq_rotation_mul,hunit,one_mul]

/-- A genuine rotation factorization bounds the transfer matrix by the
product of the two conjugacy norms. -/
theorem hsNorm_factorization_le {A M1 M2 : Matrix2} {a b : ℝ}
    (hdet : M1.det=1) (hunit : a^2+b^2=1)
    (hfactor : A=M1⁻¹*rotation a b*M2) : hsNorm A ≤ hsNorm M1*hsNorm M2 := by
  rw [hfactor,Matrix.mul_assoc]
  have h := hsNorm_mul_le M1⁻¹ (rotation a b*M2)
  rwa [hsNorm_inv hdet,hsNorm_rotation_mul hunit] at h

theorem hsNorm_one_large {A M1 M2 : Matrix2} {a b : ℝ}
    (hdet : M1.det=1) (hunit : a^2+b^2=1)
    (hfactor : A=M1⁻¹*rotation a b*M2) :
    Real.sqrt (hsNorm A) ≤ max (hsNorm M1) (hsNorm M2) := by
  have hA := hsNorm_factorization_le hdet hunit hfactor
  have hprod : hsNorm M1*hsNorm M2 ≤ (max (hsNorm M1) (hsNorm M2))^2 := by
    have h := mul_le_mul (le_max_left (hsNorm M1) (hsNorm M2))
      (le_max_right (hsNorm M1) (hsNorm M2)) (hsNorm_nonneg M2)
      ((hsNorm_nonneg M1).trans (le_max_left _ _))
    simpa only [sq] using h
  have hroot := Real.sq_sqrt (hsNorm_nonneg A)
  have hroot0 := Real.sqrt_nonneg (hsNorm A)
  have hmax0 : 0 ≤ max (hsNorm M1) (hsNorm M2) := (hsNorm_nonneg M1).trans (le_max_left _ _)
  nlinarith

/-- Exponential growth of a transfer matrix forces exponential growth of at
least one conjugacy, with exactly the halving of the exponent used in DFL17. -/
theorem hsNorm_one_large_exp {A M1 M2 : Matrix2} {a b r : ℝ}
    (hdet : M1.det=1) (hunit : a^2+b^2=1)
    (hfactor : A=M1⁻¹*rotation a b*M2) (hgrowth : Real.exp (2*r) ≤ hsNorm A) :
    Real.exp r ≤ max (hsNorm M1) (hsNorm M2) := by
  have hsqrt : Real.sqrt (Real.exp (2*r))=Real.exp r := by
    rw [show 2*r=r+r by ring,Real.exp_add]
    simpa only [sq,abs_of_pos (Real.exp_pos r)] using Real.sqrt_sq_eq_abs (Real.exp r)
  rw [← hsqrt]
  exact (Real.sqrt_le_sqrt hgrowth).trans (hsNorm_one_large hdet hunit hfactor)

#print axioms hsNorm_eq_frobenius_norm
#print axioms hsNorm_mul_le
#print axioms hsNorm_inv
#print axioms hsNorm_rotation_mul
#print axioms hsNorm_factorization_le
#print axioms hsNorm_one_large
#print axioms hsNorm_one_large_exp

end Cantor.ThinSpectrum
