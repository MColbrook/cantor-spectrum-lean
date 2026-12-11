module

public import Cantor.Operators.ReducedResolvent
public import Mathlib.Tactic.Module

/-! Genuine second-order approximate eigenvectors for a degenerate compact-
resolvent eigenvalue. The correction uses the constructed reduced resolvent,
and the residual identity is an exact equality on the original full domain. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

namespace Cantor.Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def eigenKernelProjection (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (lam : ℂ) : H →L[ℂ] H := by
  letI := eigenKernel_hasOrthogonalProjection A hA lam
  exact (eigenKernel A lam).starProjection

theorem compressedResidual_mem_eigenComplement (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (lam : ℂ) (B : H →L[ℂ] H)
    (x : eigenKernel A lam) (kappa : ℂ)
    (hcompression : eigenKernelProjection A hA lam (B x) = kappa • (x : H)) :
    B x - kappa • (x : H) ∈ eigenComplement A lam := by
  letI := eigenKernel_hasOrthogonalProjection A hA lam
  apply (eigenKernel A lam).starProjection_apply_eq_zero_iff.mp
  change (eigenKernel A lam).starProjection (B x) = kappa • (x : H) at hcompression
  rw [map_sub, map_smul, hcompression,
    Submodule.starProjection_eq_self_iff.mpr x.2, sub_self]

def perturbationCorrection (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (lam : ℂ)
    (B : H →L[ℂ] H) (x : eigenKernel A lam) (kappa : ℂ) : H :=
  reducedResolvent A hA lam (B x - kappa • (x : H))

def correctedEigenvector (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (lam : ℂ)
    (B : H →L[ℂ] H) (x : eigenKernel A lam) (kappa eps : ℂ) : H :=
  (x : H) + eps • perturbationCorrection A hA lam B x kappa

theorem correctedEigenvector_mem_domain (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (hcompact : A.HasCompactResolvent) (lam : ℂ) (B : H →L[ℂ] H)
    (x : eigenKernel A lam) (kappa eps : ℂ) :
    correctedEigenvector A hA lam B x kappa eps ∈ A.domain :=
  A.domain.add_mem (LinearPMap.mem_ker_subScalar_iff.mp x.2).1
    (A.domain.smul_mem eps (reducedResolvent_mem_domain A hA hcompact lam _))

theorem correctedEigenvector_projection (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (lam : ℂ) (B : H →L[ℂ] H) (x : eigenKernel A lam) (kappa eps : ℂ) :
    eigenKernelProjection A hA lam (correctedEigenvector A hA lam B x kappa eps) = (x : H) := by
  letI := eigenKernel_hasOrthogonalProjection A hA lam
  change (eigenKernel A lam).starProjection
    ((x : H) + eps • perturbationCorrection A hA lam B x kappa) = (x : H)
  have hy : perturbationCorrection A hA lam B x kappa ∈ eigenComplement A lam :=
    reducedResolvent_mem_eigenComplement A hA lam _
  rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr x.2,
    ((eigenKernel A lam).starProjection_apply_eq_zero_iff).mpr hy, smul_zero, add_zero]

theorem norm_le_norm_correctedEigenvector (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (lam : ℂ) (B : H →L[ℂ] H) (x : eigenKernel A lam) (kappa eps : ℂ) :
    ‖(x : H)‖ ≤ ‖correctedEigenvector A hA lam B x kappa eps‖ := by
  letI := eigenKernel_hasOrthogonalProjection A hA lam
  rw [← correctedEigenvector_projection A hA lam B x kappa eps]
  exact (eigenKernel A lam).norm_starProjection_apply_le _

theorem correctedEigenvector_ne_zero (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (lam : ℂ) (B : H →L[ℂ] H) (x : eigenKernel A lam) (hx : (x : H) ≠ 0)
    (kappa eps : ℂ) : correctedEigenvector A hA lam B x kappa eps ≠ 0 := by
  intro hz
  have h := correctedEigenvector_projection A hA lam B x kappa eps
  rw [hz, map_zero] at h
  exact hx h.symm

omit [CompleteSpace H] in
private theorem correction_algebra (x y bx byy : H) (lam kappa eps : ℂ) :
    eps • (bx + eps • byy) +
      (lam • x + eps • (lam • y - (bx - kappa • x))) -
        (lam + eps * kappa) • (x + eps • y) =
      eps ^ 2 • (byy - kappa • y) := by module

theorem correctedEigenvector_residual (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (hcompact : A.HasCompactResolvent) (lam : ℂ) (B : H →L[ℂ] H)
    (x : eigenKernel A lam) (kappa eps : ℂ)
    (hcompression : eigenKernelProjection A hA lam (B x) = kappa • (x : H)) :
    let v := correctedEigenvector A hA lam B x kappa eps
    let y := perturbationCorrection A hA lam B x kappa
    let hv := correctedEigenvector_mem_domain A hA hcompact lam B x kappa eps
    ((eps • B).toLinearMap +ᵥ A) ⟨v, hv⟩ - (lam + eps * kappa) • v =
      eps ^ 2 • (B y - kappa • y) := by
  let y := perturbationCorrection A hA lam B x kappa
  have hxDom : (x : H) ∈ A.domain := (LinearPMap.mem_ker_subScalar_iff.mp x.2).1
  have hxA : A ⟨(x : H), hxDom⟩ = lam • (x : H) :=
    (LinearPMap.mem_ker_subScalar_iff.mp x.2).2
  have hyDom : y ∈ A.domain := reducedResolvent_mem_domain A hA hcompact lam _
  have hyA : A ⟨y, hyDom⟩ = lam • y - (B x - kappa • (x : H)) :=
    reducedResolvent_action_of_mem_eigenComplement A hA hcompact lam
      (compressedResidual_mem_eigenComplement A hA lam B x kappa hcompression)
  have hpoint : (⟨correctedEigenvector A hA lam B x kappa eps,
      correctedEigenvector_mem_domain A hA hcompact lam B x kappa eps⟩ : A.domain) =
      ⟨(x : H), hxDom⟩ + eps • ⟨y, hyDom⟩ := Subtype.ext rfl
  have hApoint : A ⟨correctedEigenvector A hA lam B x kappa eps,
      correctedEigenvector_mem_domain A hA hcompact lam B x kappa eps⟩ =
      lam • (x : H) + eps • (lam • y - (B x - kappa • (x : H))) := by
    rw [hpoint]
    change A.toFun (⟨(x : H), hxDom⟩ + eps • ⟨y, hyDom⟩) = _
    rw [map_add, map_smul]
    change A ⟨(x : H), hxDom⟩ + eps • A ⟨y, hyDom⟩ = _
    rw [hxA, hyA]
  change eps • B ((x : H) + eps • y) +
    A ⟨correctedEigenvector A hA lam B x kappa eps,
      correctedEigenvector_mem_domain A hA hcompact lam B x kappa eps⟩ -
      (lam + eps * kappa) • ((x : H) + eps • y) = _
  rw [hApoint, map_add, map_smul]
  exact correction_algebra (x : H) y (B x) (B y) lam kappa eps

omit [CompleteSpace H] in
theorem norm_bounded_sub_smul_le (B : H →L[ℂ] H) (kappa : ℂ) (y : H) :
    ‖B y - kappa • y‖ ≤ (‖B‖ + ‖kappa‖) * ‖y‖ := by
  calc
    ‖B y - kappa • y‖ ≤ ‖B y‖ + ‖kappa • y‖ := norm_sub_le _ _
    _ ≤ ‖B‖ * ‖y‖ + ‖kappa‖ * ‖y‖ := by
      rw [norm_smul]
      exact add_le_add (B.le_opNorm y) le_rfl
    _ = (‖B‖ + ‖kappa‖) * ‖y‖ := by ring

theorem correctedEigenvector_residual_norm_le (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (hcompact : A.HasCompactResolvent) (lam : ℂ) (B : H →L[ℂ] H)
    (x : eigenKernel A lam) (kappa eps : ℂ)
    (hcompression : eigenKernelProjection A hA lam (B x) = kappa • (x : H)) :
    let v := correctedEigenvector A hA lam B x kappa eps
    let hv := correctedEigenvector_mem_domain A hA hcompact lam B x kappa eps
    ‖((eps • B).toLinearMap +ᵥ A) ⟨v, hv⟩ - (lam + eps * kappa) • v‖ ≤
      ‖eps‖ ^ 2 * (‖B‖ + ‖kappa‖) ^ 2 * ‖reducedResolvent A hA lam‖ * ‖(x : H)‖ := by
  dsimp only
  rw [correctedEigenvector_residual A hA hcompact lam B x kappa eps hcompression,
    norm_smul, norm_pow]
  let y := perturbationCorrection A hA lam B x kappa
  have hy : ‖y‖ ≤ ‖reducedResolvent A hA lam‖ *
      ((‖B‖ + ‖kappa‖) * ‖(x : H)‖) := by
    exact ((reducedResolvent A hA lam).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_bounded_sub_smul_le B kappa (x : H)) (norm_nonneg _))
  calc
    ‖eps‖ ^ 2 * ‖B y - kappa • y‖ ≤
        ‖eps‖ ^ 2 * ((‖B‖ + ‖kappa‖) * ‖y‖) :=
      mul_le_mul_of_nonneg_left (norm_bounded_sub_smul_le B kappa y) (sq_nonneg _)
    _ ≤ ‖eps‖ ^ 2 * ((‖B‖ + ‖kappa‖) *
        (‖reducedResolvent A hA lam‖ * ((‖B‖ + ‖kappa‖) * ‖(x : H)‖))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hy (add_nonneg (norm_nonneg _) (norm_nonneg _)))
        (sq_nonneg _)
    _ = _ := by ring

end Cantor.Operators

#print axioms Cantor.Operators.correctedEigenvector_ne_zero
#print axioms Cantor.Operators.correctedEigenvector_residual
#print axioms Cantor.Operators.correctedEigenvector_residual_norm_le
