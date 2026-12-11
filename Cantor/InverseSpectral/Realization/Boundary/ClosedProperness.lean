module

public import Cantor.Operators.ConformalImageCriterion

/-! # Filter properness passes to the actual continuous closure

This is the filter-form consequence of the operator agent's proved
closed-source norm-properness theorem. No asymptotic on the boundary is
supplied: continuity and interior properness prove it.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.Boundary

open Bornology Complex Filter Set
open scoped Topology

theorem tendsto_cobounded_on_closure {F : ℂ→ℂ} {U : Set ℂ}
    (hFc : ContinuousOn F (closure U))
    (hproper : Tendsto F (cobounded ℂ⊓𝓟 U) (cobounded ℂ)) :
    Tendsto F (cobounded ℂ⊓𝓟 (closure U)) (cobounded ℂ) := by
  rw [←tendsto_norm_atTop_iff_cobounded]
  apply Filter.tendsto_atTop.mpr
  intro R
  obtain ⟨S,hS⟩ := Cantor.Operators.norm_proper_closure_of_norm_proper hFc
    (Cantor.Operators.norm_proper_of_tendsto_cobounded hproper) R
  have hev : ∀ᶠz : ℂ in cobounded ℂ⊓𝓟 (closure U), S≤‖z‖ :=
    (tendsto_norm_cobounded_atTop.mono_left inf_le_left).eventually_ge_atTop S
  filter_upwards [hev,Filter.mem_inf_of_right (Filter.mem_principal_self (closure U))] with z hz hzU
  exact hS z hzU hz

#print axioms tendsto_cobounded_on_closure

end Cantor.InverseSpectral.Realization.Boundary
