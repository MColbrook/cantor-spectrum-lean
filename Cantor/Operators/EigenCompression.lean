module

public import Cantor.Operators.PerturbationSplitting
public import Cantor.Operators.FiniteHermitian
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-! Actual eigenspace compression of a bounded symmetric perturbation.
Compact resolvent makes this a genuinely finite-dimensional Hermitian
operator. Unequal normalized multiplication expectations force it to be
nonscalar and therefore force distinct actual perturbed spectral values. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

namespace Cantor.Operators

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem hasCompactResolvent_subScalar (A : H →ₗ.[ℂ] H)
    (hcompact : A.HasCompactResolvent) (omega : ℂ) : (A.subScalar omega).HasCompactResolvent := by
  obtain ⟨z, hz, hK⟩ := LinearPMap.hasCompactResolvent_def.mp hcompact
  have hz' : z - omega + omega ∈ A.resolventSet := by simpa only [sub_add_cancel] using hz
  apply LinearPMap.hasCompactResolvent_def.mpr
  refine ⟨z - omega, TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mpr hz', ?_⟩
  rw [TauCeti.LinearPMap.resolvent_subScalar hz', sub_add_cancel]
  exact hK

theorem eigenKernel_finiteDimensional (A : H →ₗ.[ℂ] H)
    (hcompact : A.HasCompactResolvent) (lam : ℂ) : FiniteDimensional ℂ (eigenKernel A lam) :=
  (hasCompactResolvent_subScalar A hcompact lam).finiteDimensional_ker

def eigenCompression (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (lam : ℂ)
    (B : H →L[ℂ] H) : eigenKernel A lam →L[ℂ] eigenKernel A lam := by
  letI := eigenKernel_hasOrthogonalProjection A hA lam
  exact (eigenKernel A lam).orthogonalProjectionOnto ∘L B ∘L (eigenKernel A lam).subtypeL

theorem eigenCompression_apply_coe (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (lam : ℂ)
    (B : H →L[ℂ] H) (x : eigenKernel A lam) :
    (eigenCompression A hA lam B x : H) = eigenKernelProjection A hA lam (B x) := rfl

theorem eigenCompression_symmetric (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (lam : ℂ)
    (B : H →L[ℂ] H) (hB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ) :
    (eigenCompression A hA lam B).toLinearMap.IsSymmetric := by
  letI := eigenKernel_hasOrthogonalProjection A hA lam
  intro x y
  change ⟪(eigenKernel A lam).orthogonalProjectionOnto (B x), y⟫_ℂ =
    ⟪x, (eigenKernel A lam).orthogonalProjectionOnto (B y)⟫_ℂ
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact hB x y

theorem eigenCompression_not_scalar_of_rayleigh_ne
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (lam : ℂ) (B : H →L[ℂ] H)
    (x y : eigenKernel A lam) (hx : (x : H) ≠ 0) (hy : (y : H) ≠ 0)
    (hne : Complex.re ⟪B x, (x : H)⟫_ℂ / ‖(x : H)‖ ^ 2 ≠
      Complex.re ⟪B y, (y : H)⟫_ℂ / ‖(y : H)‖ ^ 2) :
    ¬∃ k : ℝ, ∀ v : eigenKernel A lam, eigenCompression A hA lam B v = (k : ℂ) • v := by
  letI := eigenKernel_hasOrthogonalProjection A hA lam
  rintro ⟨k, hk⟩
  have hinner (v : eigenKernel A lam) :
      Complex.re ⟪B v, (v : H)⟫_ℂ = k * ‖(v : H)‖ ^ 2 := by
    have h := congrArg (fun u : eigenKernel A lam => Complex.re ⟪u, v⟫_ℂ) (hk v)
    change Complex.re ⟪(eigenKernel A lam).orthogonalProjectionOnto (B v), v⟫_ℂ =
      Complex.re ⟪(k : ℂ) • v, v⟫_ℂ at h
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at h
    simpa [inner_smul_left, inner_self_eq_norm_sq_to_K, pow_two,
      Complex.mul_re, Complex.mul_im] using h
  have hsx : ‖(x : H)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hsy : ‖(y : H)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
  have hqx : Complex.re ⟪B x, (x : H)⟫_ℂ / ‖(x : H)‖ ^ 2 = k :=
    (div_eq_iff hsx).mpr (hinner x)
  have hqy : Complex.re ⟪B y, (y : H)⟫_ℂ / ‖(y : H)‖ ^ 2 = k :=
    (div_eq_iff hsy).mpr (hinner y)
  exact hne (hqx.trans hqy.symm)

theorem nonscalar_compression_splits_actual_spectrum
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hcompact : A.HasCompactResolvent)
    (lam : ℝ) (B : H →L[ℂ] H) (hB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ)
    (hnonscalar : ¬∃ k : ℝ, ∀ x : eigenKernel A (lam : ℂ),
      eigenCompression A hA (lam : ℂ) B x = (k : ℂ) • x) :
    ∃ eps₀ : ℝ, 0 < eps₀ ∧ ∀ eps : ℝ, 0 < eps → eps < eps₀ →
      ∃ e₁ ∈ (realPerturbedOperator A B eps).realSpectrum,
        ∃ e₂ ∈ (realPerturbedOperator A B eps).realSpectrum, e₁ < e₂ := by
  haveI := eigenKernel_finiteDimensional A hcompact (lam : ℂ)
  obtain ⟨k₁, k₂, hk, x₁, x₂, hx₁, hx₂, he₁, he₂⟩ :=
    exists_distinct_eigenvectors_of_not_scalar (eigenCompression A hA (lam : ℂ) B)
      (eigenCompression_symmetric A hA (lam : ℂ) B hB) hnonscalar
  have hc₁ : eigenKernelProjection A hA (lam : ℂ) (B x₁) = (k₁ : ℂ) • (x₁ : H) := by
    rw [← eigenCompression_apply_coe]
    exact congrArg (fun u : eigenKernel A (lam : ℂ) => (u : H)) he₁
  have hc₂ : eigenKernelProjection A hA (lam : ℂ) (B x₂) = (k₂ : ℂ) • (x₂ : H) := by
    rw [← eigenCompression_apply_coe]
    exact congrArg (fun u : eigenKernel A (lam : ℂ) => (u : H)) he₂
  exact two_compressedEigenvalues_split_actual_spectrum A hA hcompact lam B hB x₁ x₂
    (by intro h; exact hx₁ (Subtype.ext h)) (by intro h; exact hx₂ (Subtype.ext h))
    k₁ k₂ hk hc₁ hc₂

end Cantor.Operators

#print axioms Cantor.Operators.eigenCompression_not_scalar_of_rayleigh_ne
#print axioms Cantor.Operators.nonscalar_compression_splits_actual_spectrum
