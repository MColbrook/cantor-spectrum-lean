module

public import Cantor.Operators.EigenReduction

/-! The genuine bounded reduced resolvent at an eigenvalue, extended by
zero on its eigenspace. Its exact full-domain action is proved from the
actual restricted resolvent identities. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

namespace Cantor.Operators

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def reducedResolvent (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (lam : ℂ) : H →L[ℂ] H :=
  (eigenComplement A lam).subtypeL ∘L
    (eigenComplementOperator A hA lam).resolvent lam ∘L
      (eigenComplement A lam).orthogonalProjectionOnto

theorem reducedResolvent_mem_domain (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (hcompact : A.HasCompactResolvent) (lam : ℂ) (y : H) :
    reducedResolvent A hA lam y ∈ A.domain := by
  have hz := eigenvalue_mem_resolventSet_eigenComplementOperator A hA hcompact lam
  have hr := LinearPMap.resolvent_mem_domain hz
    ((eigenComplement A lam).orthogonalProjectionOnto y)
  exact (LinearPMap.mem_restrict_domain _).mp hr

theorem reducedResolvent_mem_eigenComplement (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (lam : ℂ) (y : H) :
    reducedResolvent A hA lam y ∈ eigenComplement A lam :=
  ((eigenComplementOperator A hA lam).resolvent lam
    ((eigenComplement A lam).orthogonalProjectionOnto y)).2

theorem reducedResolvent_action (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (hcompact : A.HasCompactResolvent) (lam : ℂ) (y : H) :
    A ⟨reducedResolvent A hA lam y,
      reducedResolvent_mem_domain A hA hcompact lam y⟩ =
      lam • reducedResolvent A hA lam y - (eigenComplement A lam).starProjection y := by
  have hz := eigenvalue_mem_resolventSet_eigenComplementOperator A hA hcompact lam
  have h := LinearPMap.apply_resolvent hz
    ((eigenComplement A lam).orthogonalProjectionOnto y)
  have hc := congrArg (fun v : eigenComplement A lam => (v : H)) h
  simpa only [eigenComplementOperator, LinearPMap.coe_restrict_apply,
    Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_orthogonalProjectionOnto_apply,
    reducedResolvent, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] using hc

theorem reducedResolvent_action_of_mem_eigenComplement (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (hcompact : A.HasCompactResolvent) (lam : ℂ)
    {y : H} (hy : y ∈ eigenComplement A lam) :
    A ⟨reducedResolvent A hA lam y,
      reducedResolvent_mem_domain A hA hcompact lam y⟩ =
      lam • reducedResolvent A hA lam y - y := by
  rw [reducedResolvent_action A hA hcompact lam y,
    Submodule.starProjection_eq_self_iff.mpr hy]

end Cantor.Operators

#print axioms Cantor.Operators.reducedResolvent_mem_domain
#print axioms Cantor.Operators.reducedResolvent_action_of_mem_eigenComplement
