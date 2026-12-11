module

public import Cantor.Operators.EigenCompression

/-! Actual eigenspace-complement inverse bounds give stability of the
dimension of a perturbed spectral cluster. The subspace hypotheses specify
ordinary domain inclusion and a genuine residual norm bound, not a rank or
spectral conclusion. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

namespace Cantor.Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def eigenComplementInverseNorm (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (lam : ℂ) : ℝ :=
  ‖(eigenComplementOperator A hA lam).resolvent lam‖

theorem eigenComplement_inverse_norm_bound (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (hcompact : A.HasCompactResolvent) (lam : ℂ) (x : A.domain)
    (hx : (x : H) ∈ eigenComplement A lam) :
    ‖(x : H)‖ ≤ eigenComplementInverseNorm A hA lam * ‖lam • (x : H) - A x‖ := by
  let u : eigenComplement A lam := ⟨(x : H), hx⟩
  have hu : u ∈ (eigenComplementOperator A hA lam).domain :=
    (LinearPMap.mem_restrict_domain _).mpr x.2
  have hz := eigenvalue_mem_resolventSet_eigenComplementOperator A hA hcompact lam
  have hres := LinearPMap.resolvent_smul_sub_apply hz ⟨u, hu⟩
  have heq : ((lam • u - eigenComplementOperator A hA lam ⟨u, hu⟩ :
      eigenComplement A lam) : H) = lam • (x : H) - A x := by
    simp only [Submodule.coe_sub, Submodule.coe_smul, eigenComplementOperator,
      LinearPMap.coe_restrict_apply]
    rfl
  have hnorm : ‖lam • u - eigenComplementOperator A hA lam ⟨u, hu⟩‖ =
      ‖lam • (x : H) - A x‖ := congrArg norm heq
  calc
    ‖(x : H)‖ = ‖(eigenComplementOperator A hA lam).resolvent lam
        (lam • u - eigenComplementOperator A hA lam ⟨u, hu⟩)‖ :=
      (congrArg norm hres).symm
    _ ≤ eigenComplementInverseNorm A hA lam *
        ‖lam • u - eigenComplementOperator A hA lam ⟨u, hu⟩‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [hnorm]

def eigenKernelProjectionOnto (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (lam : ℂ) :
    H →L[ℂ] eigenKernel A lam := by
  letI := eigenKernel_hasOrthogonalProjection A hA lam
  exact (eigenKernel A lam).orthogonalProjectionOnto

theorem cluster_projection_injective (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (hcompact : A.HasCompactResolvent) (lam eps r : ℝ) (B : H →L[ℂ] H)
    (U : Submodule ℂ H) (hUdom : U ≤ A.domain)
    (hUbound : ∀ x : U,
      ‖realPerturbedOperator A B eps ⟨(x : H), hUdom x.2⟩ - (lam : ℂ) • (x : H)‖ ≤ r * ‖(x : H)‖)
    (hsmall : eigenComplementInverseNorm A hA (lam : ℂ) * (r + |eps| * ‖B‖) < 1) :
    Function.Injective
      ((eigenKernelProjectionOnto A hA (lam : ℂ)).toLinearMap.comp U.subtype) := by
  letI := eigenKernel_hasOrthogonalProjection A hA (lam : ℂ)
  have hzero (x : U) (hx : eigenKernelProjectionOnto A hA (lam : ℂ) x = 0) : (x : H) = 0 := by
    have hp : (eigenKernel A (lam : ℂ)).starProjection (x : H) = 0 :=
      congrArg (fun u : eigenKernel A (lam : ℂ) => (u : H)) hx
    have hxQ : (x : H) ∈ eigenComplement A (lam : ℂ) :=
      ((eigenKernel A (lam : ℂ)).starProjection_apply_eq_zero_iff).mp hp
    have hpert : realPerturbedOperator A B eps ⟨(x : H), hUdom x.2⟩ =
        (eps : ℂ) • B x + A ⟨(x : H), hUdom x.2⟩ := rfl
    have heq : (lam : ℂ) • (x : H) - A ⟨(x : H), hUdom x.2⟩ =
        -(realPerturbedOperator A B eps ⟨(x : H), hUdom x.2⟩ - (lam : ℂ) • (x : H)) +
          (eps : ℂ) • B x := by rw [hpert]; module
    have hres : ‖(lam : ℂ) • (x : H) - A ⟨(x : H), hUdom x.2⟩‖ ≤
        (r + |eps| * ‖B‖) * ‖(x : H)‖ := by
      rw [heq]
      calc
        _ ≤ ‖-(realPerturbedOperator A B eps ⟨(x : H), hUdom x.2⟩ - (lam : ℂ) • (x : H))‖ +
            ‖(eps : ℂ) • B x‖ := norm_add_le _ _
        _ = ‖realPerturbedOperator A B eps ⟨(x : H), hUdom x.2⟩ - (lam : ℂ) • (x : H)‖ +
            |eps| * ‖B x‖ := by rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ r * ‖(x : H)‖ + |eps| * (‖B‖ * ‖(x : H)‖) :=
          add_le_add (hUbound x) (mul_le_mul_of_nonneg_left (B.le_opNorm x) (abs_nonneg _))
        _ = _ := by ring
    have hinv := eigenComplement_inverse_norm_bound A hA hcompact (lam : ℂ)
      ⟨(x : H), hUdom x.2⟩ hxQ
    have hcombined := hinv.trans (mul_le_mul_of_nonneg_left hres (norm_nonneg _))
    by_contra hx0
    have hn : 0 < ‖(x : H)‖ := norm_pos_iff.mpr hx0
    have hstrict : eigenComplementInverseNorm A hA (lam : ℂ) *
        (r + |eps| * ‖B‖) * ‖(x : H)‖ < ‖(x : H)‖ := by nlinarith
    nlinarith
  intro x y hxy
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply hzero (x-y)
  change eigenKernelProjectionOnto A hA (lam : ℂ) ((x : H) - (y : H)) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr hxy

theorem cluster_finrank_le_eigenKernel (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (hcompact : A.HasCompactResolvent) (lam eps r : ℝ) (B : H →L[ℂ] H)
    (U : Submodule ℂ H) (hUdom : U ≤ A.domain)
    (hUbound : ∀ x : U,
      ‖realPerturbedOperator A B eps ⟨(x : H), hUdom x.2⟩ - (lam : ℂ) • (x : H)‖ ≤ r * ‖(x : H)‖)
    (hsmall : eigenComplementInverseNorm A hA (lam : ℂ) * (r + |eps| * ‖B‖) < 1) :
    Module.finrank ℂ U ≤ Module.finrank ℂ (eigenKernel A (lam : ℂ)) := by
  haveI := eigenKernel_finiteDimensional A hcompact (lam : ℂ)
  exact LinearMap.finrank_le_finrank_of_injective
    (cluster_projection_injective A hA hcompact lam eps r B U hUdom hUbound hsmall)

end Cantor.Operators

#print axioms Cantor.Operators.cluster_projection_injective
#print axioms Cantor.Operators.cluster_finrank_le_eigenKernel
