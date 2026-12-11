module

public import Cantor.Operators.SelfAdjointCriterion
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent

/-!
# Compact resolvent under an actual bounded symmetric perturbation

The proof uses the genuine second resolvent identity at i. Both operators are
self-adjoint by the proved bounded perturbation theorem, so i belongs to both
resolvent sets. Composition and addition of actual compact bounded operators
then give compactness of the perturbed resolvent. No smallness assumption is
imposed on the perturbation.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open Complex
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem hasCompactResolvent_bounded_perturbation {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hAc : A.HasCompactResolvent) {T : H →L[ℂ] H}
    (hTsym : ∀ u v, ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ) :
    (T.toLinearMap +ᵥ A).HasCompactResolvent := by
  let B : H →ₗ.[ℂ] H := T.toLinearMap +ᵥ A
  have hB : IsSelfAdjoint B := isSelfAdjoint_bounded_perturbation hA hTsym
  have hIA : I ∈ A.resolventSet := hA.I_mem_resolventSet
  have hIB : I ∈ B.resolventSet := hB.I_mem_resolventSet
  have hR : B.resolvent I = A.resolvent I +
      B.resolvent I ∘L T ∘L A.resolvent I := by
    apply ContinuousLinearMap.ext
    intro y
    let x := A.resolvent I y
    have hx : x ∈ A.domain := LinearPMap.resolvent_mem_domain hIA y
    have hsolve := LinearPMap.resolvent_smul_sub_apply hIB ⟨x, hx⟩
    change B.resolvent I (I • x - (T x + A ⟨x, hx⟩)) = x at hsolve
    have hAX : A ⟨x, hx⟩ = I • x - y := LinearPMap.apply_resolvent hIA y
    have hsplit : I • x - (T x + A ⟨x, hx⟩) = y - T x := by
      rw [hAX]
      abel
    rw [hsplit, map_sub] at hsolve
    exact sub_eq_iff_eq_add.mp hsolve
  apply LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent hIB
  rw [hR, FunLike.coe_add, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  have hc := hAc.isCompactOperator_resolvent hIA
  exact hc.add ((hc.clm_comp T).clm_comp (B.resolvent I))

end Cantor.Operators

#print axioms Cantor.Operators.hasCompactResolvent_bounded_perturbation
