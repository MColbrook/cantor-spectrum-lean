module

public import Cantor.Operators.PerturbationCluster
public import Cantor.Operators.BoundedSpectralCut
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Eigenbasis

/-! The cluster is the actual bounded spectral projection of the genuinely
self-adjoint centered perturbed operator. Its whole range lies in the true
domain and satisfies the norm estimate required for rank stability. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

namespace Cantor.Operators

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def centeredPerturbedOperator (A : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) (eps lam : ℝ) : H →ₗ.[ℂ] H :=
  realPerturbedOperator (realPerturbedOperator A B eps) (ContinuousLinearMap.id ℂ H) (-lam)

theorem centeredPerturbedOperator_isSelfAdjoint (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (B : H →L[ℂ] H) (hB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ) (eps lam : ℝ) :
    IsSelfAdjoint (centeredPerturbedOperator A B eps lam) :=
  realPerturbedOperator_isSelfAdjoint _ (realPerturbedOperator_isSelfAdjoint A hA B hB eps)
    _ (fun _ _ => rfl) (-lam)

theorem centeredPerturbedOperator_apply (A : H →ₗ.[ℂ] H) (B : H →L[ℂ] H)
    (eps lam : ℝ) (x : A.domain) :
    centeredPerturbedOperator A B eps lam ⟨(x : H), x.2⟩ =
      realPerturbedOperator A B eps ⟨(x : H), x.2⟩ - (lam : ℂ) • (x : H) := by
  change ((-lam : ℝ) : ℂ) • (x : H) +
    realPerturbedOperator A B eps ⟨(x : H), x.2⟩ = _
  push_cast
  module

def perturbedSpectralCluster (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (B : H →L[ℂ] H) (hB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ)
    (eps lam r : ℝ) : Submodule ℂ H :=
  (boundedSpectralCut (centeredPerturbedOperator A B eps lam)
    (centeredPerturbedOperator_isSelfAdjoint A hA B hB eps lam) r).range

theorem perturbedSpectralCluster_domain (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (B : H →L[ℂ] H) (hB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ)
    (eps lam r : ℝ) : perturbedSpectralCluster A hA B hB eps lam r ≤ A.domain :=
  boundedSpectralCutRange_domain _ _ r

theorem perturbedSpectralCluster_residual_bound (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (B : H →L[ℂ] H) (hB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ)
    (eps lam r : ℝ) (hr : 0 ≤ r) (x : perturbedSpectralCluster A hA B hB eps lam r) :
    ‖realPerturbedOperator A B eps
        ⟨(x : H), perturbedSpectralCluster_domain A hA B hB eps lam r x.2⟩ -
      (lam : ℂ) • (x : H)‖ ≤ r * ‖(x : H)‖ := by
  have h := boundedSpectralCutRange_norm_le (centeredPerturbedOperator A B eps lam)
    (centeredPerturbedOperator_isSelfAdjoint A hA B hB eps lam) r hr x
  rw [centeredPerturbedOperator_apply A B eps lam
    ⟨(x : H), perturbedSpectralCluster_domain A hA B hB eps lam r x.2⟩] at h
  exact h

theorem perturbedSpectralCluster_projection_injective (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (hcompact : A.HasCompactResolvent)
    (B : H →L[ℂ] H) (hB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ)
    (eps lam r : ℝ) (hr : 0 ≤ r)
    (hsmall : eigenComplementInverseNorm A hA (lam : ℂ) * (r + |eps| * ‖B‖) < 1) :
    Function.Injective ((eigenKernelProjectionOnto A hA (lam : ℂ)).toLinearMap.comp
      (perturbedSpectralCluster A hA B hB eps lam r).subtype) :=
  cluster_projection_injective A hA hcompact lam eps r B _
    (perturbedSpectralCluster_domain A hA B hB eps lam r)
    (perturbedSpectralCluster_residual_bound A hA B hB eps lam r hr) hsmall

theorem perturbedSpectralCluster_finiteDimensional (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (hcompact : A.HasCompactResolvent)
    (B : H →L[ℂ] H) (hB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ)
    (eps lam r : ℝ) (hr : 0 ≤ r)
    (hsmall : eigenComplementInverseNorm A hA (lam : ℂ) * (r + |eps| * ‖B‖) < 1) :
    FiniteDimensional ℂ (perturbedSpectralCluster A hA B hB eps lam r) := by
  haveI := eigenKernel_finiteDimensional A hcompact (lam : ℂ)
  exact FiniteDimensional.of_injective _
    (perturbedSpectralCluster_projection_injective A hA hcompact B hB eps lam r hr hsmall)

theorem perturbedSpectralCluster_finrank_le (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (hcompact : A.HasCompactResolvent)
    (B : H →L[ℂ] H) (hB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ)
    (eps lam r : ℝ) (hr : 0 ≤ r)
    (hsmall : eigenComplementInverseNorm A hA (lam : ℂ) * (r + |eps| * ‖B‖) < 1) :
    Module.finrank ℂ (perturbedSpectralCluster A hA B hB eps lam r) ≤
      Module.finrank ℂ (eigenKernel A (lam : ℂ)) :=
  cluster_finrank_le_eigenKernel A hA hcompact lam eps r B _
    (perturbedSpectralCluster_domain A hA B hB eps lam r)
    (perturbedSpectralCluster_residual_bound A hA B hB eps lam r hr) hsmall

theorem eigenvector_mem_perturbedSpectralCluster (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (B : H →L[ℂ] H) (hB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ)
    (eps lam r energy : ℝ) (x : A.domain)
    (hx : realPerturbedOperator A B eps ⟨(x : H), x.2⟩ = (energy : ℂ) • (x : H))
    (hnear : |energy-lam| ≤ r) : (x : H) ∈ perturbedSpectralCluster A hA B hB eps lam r := by
  have heig : centeredPerturbedOperator A B eps lam ⟨(x : H), x.2⟩ =
      ((energy-lam : ℝ) : ℂ) • (x : H) := by
    rw [centeredPerturbedOperator_apply, hx]
    push_cast
    module
  have hs : energy-lam ∈ {s : ℝ | ‖(s : ℂ)‖ ≤ r} := by
    simpa only [Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs] using hnear
  have hp := LinearPMap.spectralPVM_proj_apply_of_apply_eq_smul
    (B := {s : ℝ | ‖(s : ℂ)‖ ≤ r})
    (centeredPerturbedOperator_isSelfAdjoint A hA B hB eps lam)
    (measurableSet_le Complex.measurable_ofReal.norm measurable_const) ⟨(x : H), x.2⟩ heig
  simp only [Set.indicator_of_mem hs, Pi.one_apply, one_smul] at hp
  exact ⟨(x : H), hp⟩

end Cantor.Operators

#print axioms Cantor.Operators.perturbedSpectralCluster_finrank_le
#print axioms Cantor.Operators.eigenvector_mem_perturbedSpectralCluster
