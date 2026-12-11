module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Tactic

/-! A genuinely nonscalar finite-dimensional Hermitian operator has two
distinct real eigenvalues and actual nonzero eigenvectors. Reuses Mathlib's
proved orthonormal eigenbasis theorem; no numerical eigensolver is trusted. -/

@[expose] public noncomputable section

namespace Cantor.Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

theorem exists_distinct_eigenvectors_of_not_scalar (B : H →L[ℂ] H)
    (hB : B.toLinearMap.IsSymmetric)
    (hnonscalar : ¬∃ k : ℝ, ∀ x : H, B x = (k : ℂ) • x) :
    ∃ k₁ k₂ : ℝ, k₁ < k₂ ∧ ∃ x₁ x₂ : H,
      x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ B x₁ = (k₁ : ℂ) • x₁ ∧ B x₂ = (k₂ : ℂ) • x₂ := by
  classical
  let n := Module.finrank ℂ H
  let b := hB.eigenvectorBasis (show Module.finrank ℂ H = n from rfl)
  let k := hB.eigenvalues (show Module.finrank ℂ H = n from rfl)
  have hbk (i : Fin n) : B (b i) = (k i : ℂ) • b i := hB.apply_eigenvectorBasis rfl i
  have hbn (i : Fin n) : b i ≠ 0 := (hB.hasEigenvector_eigenvectorBasis rfl i).2
  have hex : ∃ i j : Fin n, k i ≠ k j := by
    by_contra hn
    push Not at hn
    by_cases hni : Nonempty (Fin n)
    · let i₀ : Fin n := Classical.choice hni
      apply hnonscalar
      refine ⟨k i₀, ?_⟩
      have heq : B.toLinearMap = (k i₀ : ℂ) • LinearMap.id := by
        apply b.toBasis.ext
        intro i
        simpa only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe,
          LinearMap.smul_apply, LinearMap.id_apply, hn i i₀] using hbk i
      intro x
      exact congrArg (fun f : H →ₗ[ℂ] H => f x) heq
    · haveI : IsEmpty (Fin n) := not_nonempty_iff.mp hni
      apply hnonscalar
      refine ⟨0, ?_⟩
      have heq : B.toLinearMap = 0 := b.toBasis.ext fun i => isEmptyElim i
      intro x
      simpa only [ContinuousLinearMap.coe_coe, Complex.ofReal_zero, zero_smul,
        LinearMap.zero_apply] using
        congrArg (fun f : H →ₗ[ℂ] H => f x) heq
  obtain ⟨i, j, hij⟩ := hex
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨k i, k j, hlt, b i, b j, hbn i, hbn j, hbk i, hbk j⟩
  · exact ⟨k j, k i, hgt, b j, b i, hbn j, hbn i, hbk j, hbk i⟩

end Cantor.Operators

#print axioms Cantor.Operators.exists_distinct_eigenvectors_of_not_scalar
