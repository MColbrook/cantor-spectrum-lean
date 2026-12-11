module

public import Cantor.TensorSpectrum.GraphClosure

/-!
# The closed tensor sum of arbitrary self-adjoint operators

The definition constructs an operator via its actual spectral unitary groups.
The graph theorem identifies it with the closure of the ordinary algebraic
tensor-sum graph, so the definition has the standard mathematical meaning.
-/

@[expose] public section

noncomputable section

namespace Cantor.TensorSpectrum

open TauCeti TauCeti.Semigroups MeasureTheory UniformSpace TensorProduct
open scoped TensorProduct Pointwise InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem stoneGenerator_spectralGroup {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A) :
    (A.spectralPVM hA).expGroup.stoneGenerator (A.spectralPVM hA).isUnitary_expGroup = A := by
  rw [ProjValMeasure.stoneGenerator_expGroup,hA.spectralIntegral_ofReal_spectralPVM]

def tensorSum (A : E →ₗ.[ℂ] E) (B : F →ₗ.[ℂ] F)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    Completion (E ⊗[ℂ] F) →ₗ.[ℂ] Completion (E ⊗[ℂ] F) :=
  tensorGenerator (A.spectralPVM hA).expGroup (B.spectralPVM hB).expGroup
    (A.spectralPVM hA).isUnitary_expGroup (B.spectralPVM hB).isUnitary_expGroup

theorem tensorSum_isSelfAdjoint (A : E →ₗ.[ℂ] E) (B : F →ₗ.[ℂ] F)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) : IsSelfAdjoint (tensorSum A B hA hB) :=
  isSelfAdjoint_tensorGenerator _ _ _ _

/-- Graph characterization of the ordinary closed algebraic tensor sum. -/
theorem tensorSum_graph (A : E →ₗ.[ℂ] E) (B : F →ₗ.[ℂ] F)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    (tensorSum A B hA hB).graph =
      (Submodule.span ℂ (Set.range fun p : A.domain × B.domain =>
        (((((p.1:E) ⊗ₜ[ℂ] (p.2:F) : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F))),
          (((A p.1 ⊗ₜ[ℂ] (p.2:F) : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F)) +
            ((((p.1:E) ⊗ₜ[ℂ] B p.2 : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F))))))).topologicalClosure := by
  have h := closure_algebraicTensorGraph_eq (A.spectralPVM hA).expGroup (B.spectralPVM hB).expGroup
    (A.spectralPVM hA).isUnitary_expGroup (B.spectralPVM hB).isUnitary_expGroup
  unfold algebraicTensorGraph at h
  rw [stoneGenerator_spectralGroup hA,stoneGenerator_spectralGroup hB] at h
  simpa only [tensorSum] using h.symm

theorem tensorSum_realSpectrum (A : E →ₗ.[ℂ] E) (B : F →ₗ.[ℂ] F)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {alpha beta : ℝ}
    (hAlow : ∀ x : A.domain, alpha*‖(x:E)‖^2 ≤ Complex.re ⟪A x,(x:E)⟫_ℂ)
    (hBlow : ∀ y : B.domain, beta*‖(y:F)‖^2 ≤ Complex.re ⟪B y,(y:F)⟫_ℂ) :
    (tensorSum A B hA hB).realSpectrum = A.realSpectrum+B.realSpectrum := by
  have hgenA := stoneGenerator_spectralGroup hA
  have hgenB := stoneGenerator_spectralGroup hB
  have hlowA : ∀ x : ((A.spectralPVM hA).expGroup.stoneGenerator
      (A.spectralPVM hA).isUnitary_expGroup).domain,
      alpha*‖(x:E)‖^2 ≤ Complex.re ⟪(A.spectralPVM hA).expGroup.stoneGenerator
        (A.spectralPVM hA).isUnitary_expGroup x,(x:E)⟫_ℂ := by
    rw [hgenA]
    exact hAlow
  have hlowB : ∀ y : ((B.spectralPVM hB).expGroup.stoneGenerator
      (B.spectralPVM hB).isUnitary_expGroup).domain,
      beta*‖(y:F)‖^2 ≤ Complex.re ⟪(B.spectralPVM hB).expGroup.stoneGenerator
        (B.spectralPVM hB).isUnitary_expGroup y,(y:F)⟫_ℂ := by
    rw [hgenB]
    exact hBlow
  simpa only [tensorSum,hgenA,hgenB] using realSpectrum_tensorGenerator_of_semibounded
    (A.spectralPVM hA).expGroup (B.spectralPVM hB).expGroup
    (A.spectralPVM hA).isUnitary_expGroup (B.spectralPVM hB).isUnitary_expGroup hlowA hlowB

theorem stonePVM_spectralGroup {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A) :
    stonePVM (A.spectralPVM hA).expGroup (A.spectralPVM hA).isUnitary_expGroup = A.spectralPVM hA := by
  unfold stonePVM
  congr 1
  exact stoneGenerator_spectralGroup hA

theorem tensorSum_absolutelyContinuous_of_right (A : E →ₗ.[ℂ] E) (B : F →ₗ.[ℂ] F)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hAC : ∀ y, (B.spectralPVM hB).diag y ≪ volume) :
    ∀ z, ((tensorSum A B hA hB).spectralPVM (tensorSum_isSelfAdjoint A B hA hB)).diag z ≪ volume := by
  have hright : ∀ y, (stonePVM (B.spectralPVM hB).expGroup
      (B.spectralPVM hB).isUnitary_expGroup).diag y ≪ volume := by
    simpa only [stonePVM_spectralGroup] using hAC
  exact tensor_stone_absolutelyContinuous_of_right _ _ _ _ hright

theorem tensorSum_absolutelyContinuous_of_left (A : E →ₗ.[ℂ] E) (B : F →ₗ.[ℂ] F)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hAC : ∀ x, (A.spectralPVM hA).diag x ≪ volume) :
    ∀ z, ((tensorSum A B hA hB).spectralPVM (tensorSum_isSelfAdjoint A B hA hB)).diag z ≪ volume := by
  have hleft : ∀ x, (stonePVM (A.spectralPVM hA).expGroup
      (A.spectralPVM hA).isUnitary_expGroup).diag x ≪ volume := by
    simpa only [stonePVM_spectralGroup] using hAC
  exact tensor_stone_absolutelyContinuous_of_left _ _ _ _ hleft

theorem tensorSum_lowerBound (A : E →ₗ.[ℂ] E) (B : F →ₗ.[ℂ] F)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {alpha beta : ℝ}
    (hAlow : ∀ x : A.domain, alpha*‖(x:E)‖^2 ≤ Complex.re ⟪A x,(x:E)⟫_ℂ)
    (hBlow : ∀ y : B.domain, beta*‖(y:F)‖^2 ≤ Complex.re ⟪B y,(y:F)⟫_ℂ) :
    ∀ z : (tensorSum A B hA hB).domain,
      (alpha+beta)*‖(z:Completion (E ⊗[ℂ] F))‖^2 ≤
        Complex.re ⟪tensorSum A B hA hB z,(z:Completion (E ⊗[ℂ] F))⟫_ℂ := by
  apply ((tensorSum_isSelfAdjoint A B hA hB).realSpectrum_subset_Ici_iff (alpha+beta)).mp
  rw [tensorSum_realSpectrum A B hA hB hAlow hBlow]
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact add_le_add (hA.realSpectrum_subset_Ici hAlow ha) (hB.realSpectrum_subset_Ici hBlow hb)

#print axioms tensorSum_realSpectrum
#print axioms tensorSum_graph
#print axioms tensorSum_absolutelyContinuous_of_right
#print axioms tensorSum_absolutelyContinuous_of_left

end Cantor.TensorSpectrum
