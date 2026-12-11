module

public import Cantor.Operators.CompactSpectrum
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Reducing

/-! The genuine restriction of a self-adjoint compact-resolvent operator to
the orthogonal complement of one eigenspace is self-adjoint with compact
resolvent. The removed eigenvalue is a genuine resolvent point there. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

namespace Cantor.Operators

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev eigenKernel (A : H →ₗ.[ℂ] H) (lam : ℂ) : Submodule ℂ H :=
  (A.subScalar lam).ker

abbrev eigenComplement (A : H →ₗ.[ℂ] H) (lam : ℂ) : Submodule ℂ H :=
  (eigenKernel A lam)ᗮ

theorem eigenKernel_isClosed (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (lam : ℂ) :
    IsClosed (eigenKernel A lam : Set H) := by
  have hset : (eigenKernel A lam : Set H) =
      (fun x : H => (x, lam • x)) ⁻¹' (A.graph : Set (H × H)) := by
    ext x
    exact LinearPMap.mem_ker_subScalar_iff_mem_graph
  rw [hset]
  exact hA.isClosed.preimage (continuous_id.prodMk (continuous_const.smul continuous_id))

theorem eigenKernel_hasOrthogonalProjection (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (lam : ℂ) : (eigenKernel A lam).HasOrthogonalProjection := by
  haveI := (eigenKernel_isClosed A hA lam).completeSpace_coe
  infer_instance

theorem eigenKernel_invariant (A : H →ₗ.[ℂ] H) (lam : ℂ) :
    A.IsInvariant (eigenKernel A lam) := by
  apply LinearPMap.isInvariant_iff.mpr
  intro x hx
  obtain ⟨_hdom, hAx⟩ := LinearPMap.mem_ker_subScalar_iff.mp hx
  rw [hAx]
  exact (eigenKernel A lam).smul_mem lam hx

theorem eigenComplement_invariant (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (lam : ℂ) :
    A.IsInvariant (eigenComplement A lam) := by
  have hsym : A.IsFormalAdjoint A := by
    have h := A.adjoint_isFormalAdjoint hA.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hA] at h
  apply LinearPMap.isInvariant_iff.mpr
  intro x hx
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  obtain ⟨hyDom, hyEq⟩ := LinearPMap.mem_ker_subScalar_iff.mp hy
  rw [← hsym ⟨y, hyDom⟩ x, hyEq, inner_smul_left,
    (Submodule.mem_orthogonal _ _).mp hx y hy, mul_zero]

theorem eigenKernel_reducing (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (lam : ℂ) :
    letI := eigenKernel_hasOrthogonalProjection A hA lam
    A.IsReducing (eigenKernel A lam) := by
  letI := eigenKernel_hasOrthogonalProjection A hA lam
  refine ⟨fun _hx => ?_, eigenKernel_invariant A lam, eigenComplement_invariant A hA lam⟩
  exact (LinearPMap.mem_ker_subScalar_iff.mp
    ((eigenKernel A lam).starProjection_apply_mem _)).1

def eigenComplementOperator (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (lam : ℂ) :
    eigenComplement A lam →ₗ.[ℂ] eigenComplement A lam :=
  A.restrict (eigenComplement_invariant A hA lam).apply_mem

theorem eigenComplementOperator_isSelfAdjoint (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (lam : ℂ) : IsSelfAdjoint (eigenComplementOperator A hA lam) := by
  letI := eigenKernel_hasOrthogonalProjection A hA lam
  exact (eigenKernel_reducing A hA lam).orthogonal.isSelfAdjoint_restrict hA

theorem eigenComplementOperator_hasCompactResolvent (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (hcompact : A.HasCompactResolvent) (lam : ℂ) :
    (eigenComplementOperator A hA lam).HasCompactResolvent := by
  letI := eigenKernel_hasOrthogonalProjection A hA lam
  exact (eigenKernel_reducing A hA lam).orthogonal.hasCompactResolvent_restrict hcompact

theorem eigenvalue_mem_resolventSet_eigenComplementOperator (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (hcompact : A.HasCompactResolvent) (lam : ℂ) :
    lam ∈ (eigenComplementOperator A hA lam).resolventSet := by
  by_contra hn
  have hc := (LinearPMap.mem_spectrum_iff (eigenComplementOperator A hA lam) lam).mpr hn
  obtain ⟨x, hx0, hAx⟩ :=
    (mem_spectrum_iff_eigenvector_of_hasCompactResolvent _
      (eigenComplementOperator_hasCompactResolvent A hA hcompact lam) lam).mp hc
  have hdom : x.1.1 ∈ A.domain :=
    (LinearPMap.mem_restrict_domain _).mp x.2
  have hglobal : A ⟨x.1.1, hdom⟩ = lam • x.1.1 := by
    have h := congrArg (fun v : eigenComplement A lam => (v : H)) hAx
    simpa only [eigenComplementOperator, LinearPMap.coe_restrict_apply,
      Submodule.coe_smul] using h
  have hxK : x.1.1 ∈ eigenKernel A lam :=
    LinearPMap.mem_ker_subScalar_iff.mpr ⟨hdom, hglobal⟩
  have hinner : ⟪x.1.1, x.1.1⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp x.1.2 x.1.1 hxK
  exact hx0 (Subtype.ext (inner_self_eq_zero.mp hinner))

end Cantor.Operators

#print axioms Cantor.Operators.eigenComplementOperator_isSelfAdjoint
#print axioms Cantor.Operators.eigenComplementOperator_hasCompactResolvent
#print axioms Cantor.Operators.eigenvalue_mem_resolventSet_eigenComplementOperator
