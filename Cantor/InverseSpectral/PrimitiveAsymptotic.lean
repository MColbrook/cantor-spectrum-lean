module

public import Cantor.InverseSpectral.PrimitiveInfinity
public import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Integrable derivative asymptotics imply an actual primitive limit

This interface accepts a proved whole-half-plane Big-O estimate and
constructs the constants and radius used by the affine-path proof.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral

open Asymptotics Bornology Complex Filter Set UpperHalfPlane
open scoped Topology

theorem exists_tendsto_primitive_atInfinity_of_isBigO
    {F f : ℂ→ℂ} (hder : ∀z∈upperHalfPlaneSet,HasDerivAt F (f z) z)
    {S : ℝ} (hS : S< -1)
    (hO : f=O[cobounded ℂ⊓𝓟 upperHalfPlaneSet] (fun z : ℂ=>z^(S:ℂ))) :
    ∃v : ℂ,Tendsto F (cobounded ℂ⊓𝓟 upperHalfPlaneSet) (𝓝 v) := by
  obtain ⟨C,hC⟩ := hO.bound
  have hev : ∀ᶠz : ℂ in cobounded ℂ⊓𝓟 upperHalfPlaneSet,
      ‖f z‖≤max C 1*‖z‖ ^ S := by
    filter_upwards [hC] with z hz
    rw [Complex.norm_cpow_real] at hz
    exact hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  rw [eventually_inf_principal,Filter.hasBasis_cobounded_norm.eventually_iff] at hev
  obtain ⟨R0,_,hR0⟩ := hev
  apply exists_tendsto_primitive_atInfinity_of_upperHalfPlane_power_bound hder
    (lt_of_lt_of_le zero_lt_one (le_max_right C 1))
    (lt_of_lt_of_le zero_lt_one (le_max_right R0 1)) ?_ hS
  intro z hz hR
  exact hR0 ((le_max_left R0 1).trans hR) hz

#print axioms exists_tendsto_primitive_atInfinity_of_isBigO

end Cantor.InverseSpectral
