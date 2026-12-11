module

public import Cantor.Operators.PerturbationCorrection
public import Cantor.Operators.ApproximateSpectrum
public import Cantor.Operators.CompactPerturbation

/-! Distinct first-order compressed eigenvalues produce distinct genuine
spectral values for every sufficiently small positive perturbation. All
operators and residual estimates refer to the full actual unbounded domain.
The proof uses the constructed reduced resolvent, rather than analytic
eigenbranches assumed as an input. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

namespace Cantor.Operators

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def realPerturbedOperator (A : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) (eps : ℝ) : H →ₗ.[ℂ] H :=
  ((eps : ℂ) • B).toLinearMap +ᵥ A

theorem realPerturbedOperator_isSelfAdjoint (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (B : H →L[ℂ] H) (hB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ) (eps : ℝ) :
    IsSelfAdjoint (realPerturbedOperator A B eps) := by
  apply isSelfAdjoint_bounded_perturbation hA
  intro x y
  simp only [ContinuousLinearMap.smul_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, hB]

theorem realPerturbedOperator_hasCompactResolvent (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (hcompact : A.HasCompactResolvent) (B : H →L[ℂ] H)
    (hB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ) (eps : ℝ) :
    (realPerturbedOperator A B eps).HasCompactResolvent := by
  apply hasCompactResolvent_bounded_perturbation hA hcompact
  intro x y
  simp only [ContinuousLinearMap.smul_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, hB]

def correctionBound (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (lam : ℂ)
    (B : H →L[ℂ] H) (kappa : ℂ) : ℝ :=
  (‖B‖ + ‖kappa‖) ^ 2 * ‖reducedResolvent A hA lam‖

theorem correctionBound_nonneg (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (lam : ℂ)
    (B : H →L[ℂ] H) (kappa : ℂ) : 0 ≤ correctionBound A hA lam B kappa := by
  exact mul_nonneg (sq_nonneg _) (norm_nonneg _)

theorem exists_spectralPoint_near_compressedEigenvalue
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hcompact : A.HasCompactResolvent)
    (lam : ℝ) (B : H →L[ℂ] H) (hB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ)
    (x : eigenKernel A (lam : ℂ)) (hx : (x : H) ≠ 0) (kappa eps : ℝ) (heps : eps ≠ 0)
    (hcompression : eigenKernelProjection A hA (lam : ℂ) (B x) = (kappa : ℂ) • (x : H)) :
    ∃ energy ∈ (realPerturbedOperator A B eps).realSpectrum,
      |energy - (lam + eps * kappa)| <
        eps ^ 2 * (correctionBound A hA (lam : ℂ) B (kappa : ℂ) + 1) := by
  let v := correctedEigenvector A hA (lam : ℂ) B x (kappa : ℂ) (eps : ℂ)
  have hv : v ∈ (realPerturbedOperator A B eps).domain :=
    correctedEigenvector_mem_domain A hA hcompact (lam : ℂ) B x (kappa : ℂ) (eps : ℂ)
  have hv0 : v ≠ 0 :=
    correctedEigenvector_ne_zero A hA (lam : ℂ) B x hx (kappa : ℂ) (eps : ℂ)
  have hvnorm : ‖(x : H)‖ ≤ ‖v‖ :=
    norm_le_norm_correctedEigenvector A hA (lam : ℂ) B x (kappa : ℂ) (eps : ℂ)
  have hres : ‖realPerturbedOperator A B eps ⟨v, hv⟩ -
      ((lam + eps * kappa : ℝ) : ℂ) • v‖ ≤
      eps ^ 2 * correctionBound A hA (lam : ℂ) B (kappa : ℂ) * ‖(x : H)‖ := by
    simpa only [realPerturbedOperator, correctionBound, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_assoc] using
      (correctedEigenvector_residual_norm_le A hA hcompact (lam : ℂ) B x
        (kappa : ℂ) (eps : ℂ) hcompression)
  have hC := correctionBound_nonneg A hA (lam : ℂ) B (kappa : ℂ)
  have hsq : 0 < eps ^ 2 := sq_pos_iff.mpr heps
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  apply exists_realSpectrum_abs_sub_lt_of_residual_lt _
    (realPerturbedOperator_isSelfAdjoint A hA B hB eps) ⟨v, hv⟩
  have hres' := hres.trans (mul_le_mul_of_nonneg_left hvnorm (mul_nonneg hsq.le hC))
  exact lt_of_le_of_lt hres' (by nlinarith [mul_pos hsq hn])

theorem two_compressedEigenvalues_split_actual_spectrum
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hcompact : A.HasCompactResolvent)
    (lam : ℝ) (B : H →L[ℂ] H) (hB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ)
    (x₁ x₂ : eigenKernel A (lam : ℂ)) (hx₁ : (x₁ : H) ≠ 0) (hx₂ : (x₂ : H) ≠ 0)
    (k₁ k₂ : ℝ) (hk : k₁ < k₂)
    (hc₁ : eigenKernelProjection A hA (lam : ℂ) (B x₁) = (k₁ : ℂ) • (x₁ : H))
    (hc₂ : eigenKernelProjection A hA (lam : ℂ) (B x₂) = (k₂ : ℂ) • (x₂ : H)) :
    ∃ eps₀ : ℝ, 0 < eps₀ ∧ ∀ eps : ℝ, 0 < eps → eps < eps₀ →
      ∃ e₁ ∈ (realPerturbedOperator A B eps).realSpectrum,
        ∃ e₂ ∈ (realPerturbedOperator A B eps).realSpectrum, e₁ < e₂ := by
  let C₁ := correctionBound A hA (lam : ℂ) B (k₁ : ℂ)
  let C₂ := correctionBound A hA (lam : ℂ) B (k₂ : ℂ)
  have hC₁ : 0 ≤ C₁ := correctionBound_nonneg A hA (lam : ℂ) B (k₁ : ℂ)
  have hC₂ : 0 ≤ C₂ := correctionBound_nonneg A hA (lam : ℂ) B (k₂ : ℂ)
  have hD : 0 < C₁ + C₂ + 2 := by linarith
  refine ⟨(k₂ - k₁) / (C₁ + C₂ + 2), div_pos (sub_pos.mpr hk) hD, ?_⟩
  intro eps heps heps0
  obtain ⟨e₁, he₁, herr₁⟩ := exists_spectralPoint_near_compressedEigenvalue
    A hA hcompact lam B hB x₁ hx₁ k₁ eps heps.ne' hc₁
  obtain ⟨e₂, he₂, herr₂⟩ := exists_spectralPoint_near_compressedEigenvalue
    A hA hcompact lam B hB x₂ hx₂ k₂ eps heps.ne' hc₂
  refine ⟨e₁, he₁, e₂, he₂, ?_⟩
  have hsmall : eps * (C₁ + C₂ + 2) < k₂ - k₁ := (lt_div_iff₀ hD).mp heps0
  have hsep : eps ^ 2 * (C₁ + C₂ + 2) < eps * (k₂ - k₁) := by
    nlinarith [mul_pos heps (sub_pos.mpr hsmall)]
  have hupper := (abs_lt.mp herr₁).2
  have hlower := (abs_lt.mp herr₂).1
  change e₁ - (lam + eps * k₁) < eps ^ 2 * (C₁ + 1) at hupper
  change -(eps ^ 2 * (C₂ + 1)) < e₂ - (lam + eps * k₂) at hlower
  nlinarith

end Cantor.Operators

#print axioms Cantor.Operators.exists_spectralPoint_near_compressedEigenvalue
#print axioms Cantor.Operators.two_compressedEigenvalues_split_actual_spectrum
