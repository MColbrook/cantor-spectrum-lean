module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

/-!
# The exact real unimodular band-edge algebra

For a real 2×2 matrix of determinant one and ρ²=1, trace 2ρ is
equivalent to an actual nonzero complex eigenvector of eigenvalue ρ.
The proof constructs a real eigenvector and proves the converse directly
by elimination; it is independent of all differential and spectral APIs.
-/

@[expose] public section

namespace Cantor.Operators

theorem detOne_edgeTrace_iff_complex_eigenvector (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : A.det = 1) (ρ : ℝ) (hρ : ρ ^ 2 = 1) :
    A 0 0 + A 1 1 = 2 * ρ ↔
      ∃ z₀ z₁ : ℂ, (z₀ ≠ 0 ∨ z₁ ≠ 0) ∧
        (A 0 0 : ℂ) * z₀ + (A 0 1 : ℂ) * z₁ = (ρ : ℂ) * z₀ ∧
        (A 1 0 : ℂ) * z₀ + (A 1 1 : ℂ) * z₁ = (ρ : ℂ) * z₁ := by
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using hdet
  constructor
  · intro ht
    by_cases hb : A 0 1 = 0
    · have hd0 : A 0 0 * A 1 1 = 1 := by simpa only [hb, zero_mul, sub_zero] using hd
      have hs : (A 0 0 - ρ) ^ 2 = 0 := by
        nlinarith [congrArg (fun x : ℝ => A 0 0 * x) ht]
      have ha : A 0 0 = ρ := sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
      have hd' : A 1 1 = ρ := by linarith
      refine ⟨0, 1, Or.inr one_ne_zero, ?_, ?_⟩ <;> simp [hb, ha, hd']
    · refine ⟨(A 0 1 : ℂ), ((ρ - A 0 0 : ℝ) : ℂ), Or.inl ?_, ?_, ?_⟩
      · exact_mod_cast hb
      · push_cast
        ring
      · norm_cast
        nlinarith [congrArg (fun x : ℝ => ρ * x) ht]
  · rintro ⟨z₀, z₁, hz, he₀, he₁⟩
    have hzero₀ :
        ((((A 0 0 - ρ) * (A 1 1 - ρ) - A 0 1 * A 1 0 : ℝ) : ℂ)) * z₀ = 0 := by
      push_cast
      linear_combination ((A 1 1 : ℂ) - ρ) * he₀ - (A 0 1 : ℂ) * he₁
    have hzero₁ :
        ((((A 0 0 - ρ) * (A 1 1 - ρ) - A 0 1 * A 1 0 : ℝ) : ℂ)) * z₁ = 0 := by
      push_cast
      linear_combination ((A 0 0 : ℂ) - ρ) * he₁ - (A 1 0 : ℂ) * he₀
    have hcomplex : (((A 0 0 - ρ) * (A 1 1 - ρ) - A 0 1 * A 1 0 : ℝ) : ℂ) = 0 := by
      rcases hz with hz | hz
      · exact (mul_eq_zero.mp hzero₀).resolve_right hz
      · exact (mul_eq_zero.mp hzero₁).resolve_right hz
    have hreal : (A 0 0 - ρ) * (A 1 1 - ρ) - A 0 1 * A 1 0 = 0 := by
      exact_mod_cast hcomplex
    have ht : ρ * (A 0 0 + A 1 1) = 2 := by nlinarith
    calc
      A 0 0 + A 1 1 = ρ ^ 2 * (A 0 0 + A 1 1) := by rw [hρ, one_mul]
      _ = ρ * (ρ * (A 0 0 + A 1 1)) := by ring
      _ = ρ * 2 := by rw [ht]
      _ = 2 * ρ := mul_comm _ _

end Cantor.Operators

#print axioms Cantor.Operators.detOne_edgeTrace_iff_complex_eigenvector
