module

public import Cantor.ThinSpectrum.MatrixGrowth
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Actual exponential growth of hyperbolic transfer powers

For a real determinant-one 2×2 matrix with trace outside [-2,2], an explicit
real characteristic root has absolute value greater than one. Its actual
membership in the matrix spectrum, spectral mapping for powers, and the
Banach-algebra norm bound give exponential growth of transfer powers.

The proof uses Mathlib's algebraic spectral mapping and its quasispectrum
norm bound (Jireh Loreaux, Apache-2.0). The latter applies to the genuine
Frobenius norm without a false assumption that the norm of the identity is 1.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Matrix
open scoped Matrix.Norms.Frobenius

theorem matrix2_mem_real_spectrum_iff (A : Matrix2) (r : ℝ) :
    r ∈ spectrum ℝ A ↔ r^2-(A 0 0+A 1 1)*r+A.det=0 := by
  have heval : A.charpoly.eval r=r^2-(A 0 0+A 1 1)*r+A.det := by
    rw [Matrix.eval_charpoly]
    simp [Matrix.det_fin_two]
    ring
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
  change A.charpoly.eval r=0 ↔ _
  rw [heval]

/-- The expanding root is a genuine spectral value, rather than a growth
assumption about a transfer matrix. -/
theorem exists_expanding_real_spectral_value_with_bound {A : Matrix2}
    (hdet : A.det=1) (htrace : 2 < |A 0 0+A 1 1|) :
    ∃ r : ℝ, r ∈ spectrum ℝ A ∧ 1 < |r| ∧ |A 0 0+A 1 1|/2 ≤ |r| := by
  let s := A 0 0+A 1 1
  have hdisc : 0 < s^2-4 := by
    have habs := sq_abs s
    dsimp [s] at habs ⊢
    nlinarith [abs_nonneg (A 0 0+A 1 1)]
  have hroot := Real.sq_sqrt hdisc.le
  have hroot0 := Real.sqrt_nonneg (s^2-4)
  rcases lt_or_gt_of_ne (by
      intro hz
      have : |A 0 0+A 1 1|=0 := by simpa [s] using congrArg abs hz
      linarith : s≠0) with hs | hs
  · let r := (s-Real.sqrt (s^2-4))/2
    have hs' : s < -2 := by
      have habs : |s| = -s := abs_of_neg hs
      rw [show |A 0 0+A 1 1|=|s| by rfl,habs] at htrace
      linarith
    refine ⟨r,(matrix2_mem_real_spectrum_iff A r).mpr ?_,?_,?_⟩
    · rw [hdet]
      dsimp [r,s] at *
      nlinarith
    · have hr : r < -1 := by dsimp [r]; linarith
      rw [abs_of_neg (lt_trans hr (by norm_num))]
      linarith
    · have hr : r < 0 := by dsimp [r]; linarith
      rw [abs_of_neg hr,show |A 0 0+A 1 1| = -s by exact abs_of_neg hs]
      dsimp [r]
      linarith
  · let r := (s+Real.sqrt (s^2-4))/2
    have hs' : 2 < s := by
      have habs : |s| = s := abs_of_pos hs
      rw [show |A 0 0+A 1 1|=|s| by rfl,habs] at htrace
      exact htrace
    refine ⟨r,(matrix2_mem_real_spectrum_iff A r).mpr ?_,?_,?_⟩
    · rw [hdet]
      dsimp [r,s] at *
      nlinarith
    · have hr : 1 < r := by dsimp [r]; linarith
      rwa [abs_of_pos (lt_trans (by norm_num) hr)]
    · have hr : 0 < r := by dsimp [r]; linarith
      rw [abs_of_pos hr,show |A 0 0+A 1 1| = s by exact abs_of_pos hs]
      dsimp [r]
      linarith

theorem exists_expanding_real_spectral_value {A : Matrix2}
    (hdet : A.det=1) (htrace : 2 < |A 0 0+A 1 1|) :
    ∃ r : ℝ, r ∈ spectrum ℝ A ∧ 1 < |r| := by
  obtain ⟨r,hr,hrlarge,_⟩ := exists_expanding_real_spectral_value_with_bound hdet htrace
  exact ⟨r,hr,hrlarge⟩

theorem real_spectral_power_growth {A : Matrix2} {r : ℝ}
    (hr : r ∈ spectrum ℝ A) (n : ℕ) : |r|^n ≤ hsNorm (A^n) := by
  have hspec := spectrum.pow_mem_pow A n hr
  have hnorm := quasispectrum.norm_le_norm_of_mem
    (spectrum_subset_quasispectrum ℝ (A^n) hspec)
  simpa only [norm_pow,Real.norm_eq_abs,hsNorm_eq_frobenius_norm] using hnorm

/-- A positive exponential rate and the lower bound for every repetition
count follow from the hyperbolicity condition on the actual matrix. -/
theorem hyperbolic_transfer_power_growth {A : Matrix2}
    (hdet : A.det=1) (htrace : 2 < |A 0 0+A 1 1|) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Real.exp ((n:ℝ)*c) ≤ hsNorm (A^n) := by
  obtain ⟨r,hr,hrlarge⟩ := exists_expanding_real_spectral_value hdet htrace
  refine ⟨Real.log |r|,Real.log_pos hrlarge,fun n => ?_⟩
  have hexp : Real.exp ((n:ℝ)*Real.log |r|)=|r|^n := by
    rw [Real.exp_natCast_mul,Real.exp_log (by linarith : 0 < |r|)]
  rw [hexp]
  exact real_spectral_power_growth hr n

/-- A uniform lower bound on the absolute trace gives an explicit uniform
rate; the matrix itself may vary throughout a family. -/
theorem transfer_power_growth_of_trace_lower {A : Matrix2} {eta : ℝ}
    (hdet : A.det=1) (heta : 2 < eta) (htrace : eta ≤ |A 0 0+A 1 1|) (n : ℕ) :
    Real.exp ((n:ℝ)*Real.log (eta/2)) ≤ hsNorm (A^n) := by
  obtain ⟨r,hr,_hrlarge,hrbound⟩ :=
    exists_expanding_real_spectral_value_with_bound hdet (heta.trans_le htrace)
  have heta0 : 0 < eta/2 := by linarith
  rw [Real.exp_natCast_mul,Real.exp_log heta0]
  apply le_trans (pow_le_pow_left₀ heta0.le (show eta/2 ≤ |r| by linarith) n)
  exact real_spectral_power_growth hr n

#print axioms matrix2_mem_real_spectrum_iff
#print axioms exists_expanding_real_spectral_value
#print axioms exists_expanding_real_spectral_value_with_bound
#print axioms real_spectral_power_growth
#print axioms hyperbolic_transfer_power_growth
#print axioms transfer_power_growth_of_trace_lower

end Cantor.ThinSpectrum

