module

public import TauCeti.Topology.Covering.Proper
public import TauCeti.Topology.Homotopy.Covering
public import TauCeti.Topology.Covering.Clopen
public import TauCeti.Topology.Maps.Proper.Metric
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Analysis.Normed.Group.Bounded

/-! # The global inverse step for finite real Abel coordinates

A bounded displacement from a linear coordinate homeomorphism gives a proper
map. For a local homeomorphism, the actual covering theorem and simply
connected injectivity then produce a genuine global homeomorphism.
-/

@[expose] public section

namespace Cantor.InverseSpectral.Realization

open Set Metric Function

theorem isProperMap_of_bounded_sub_homeomorph
    {E F : Type*} [TopologicalSpace E] [T2Space E]
    [NormedAddCommGroup F] [ProperSpace F]
    (A : E ≃ₜ F) {f : E → F} (hf : Continuous f) {B : ℝ}
    (hbound : ∀ x, ‖f x-A x‖≤B) : IsProperMap f := by
  apply A.isProperMap.of_dist_le hf
  intro x
  rw [dist_eq_norm, norm_sub_rev]
  exact hbound x

theorem bijective_of_localHomeomorph_bounded_sub_homeomorph
    {E F : Type*} [TopologicalSpace E] [T2Space E] [PathConnectedSpace E]
    [NormedAddCommGroup F] [ProperSpace F] [SimplyConnectedSpace F]
    (A : E ≃ₜ F) {f : E → F} (hf : IsLocalHomeomorph f) {B : ℝ}
    (hbound : ∀ x, ‖f x-A x‖≤B) : Bijective f := by
  have hp := isProperMap_of_bounded_sub_homeomorph A hf.continuous hbound
  have hcov := hf.isCoveringMap_of_isProperMap hp
  exact ⟨hcov.injective,hcov.surjective⟩

/-- The actual global inverse, whose forward map is definitionally `f`. -/
noncomputable def abelHomeomorphOfBoundedDisplacement
    {E F : Type*} [TopologicalSpace E] [T2Space E] [PathConnectedSpace E]
    [NormedAddCommGroup F] [ProperSpace F] [SimplyConnectedSpace F]
    (A : E ≃ₜ F) (f : E → F) (hf : IsLocalHomeomorph f) (B : ℝ)
    (hbound : ∀ x, ‖f x-A x‖≤B) : E ≃ₜ F :=
  hf.toHomeomorphOfBijective (bijective_of_localHomeomorph_bounded_sub_homeomorph A hf hbound)

#print axioms isProperMap_of_bounded_sub_homeomorph
#print axioms bijective_of_localHomeomorph_bounded_sub_homeomorph
#print axioms abelHomeomorphOfBoundedDisplacement

end Cantor.InverseSpectral.Realization
