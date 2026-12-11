module

public import Cantor.InverseSpectral.DirectCauchy.DenjoySimilarity
public import Mathlib.Topology.Algebra.Module.Equiv

/-! # The actual affine similarity is proper and preserves genuine potentials

Its quantitative norm lower bound proves full planar escape. Actual
positive harmonic zero-carrier potentials pull back with every property
proved, for use in the scaled harmonic-measure comparison.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Metric Set Filter TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem tendsto_denjoySimilarity_cobounded (c : ℝ) {R : ℝ} (hR : 0 < R) :
    Tendsto (denjoySimilarity c R) (cobounded ℂ) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop ((b+|c|)/R)] with z hz
  have hl : R*‖z‖ ≤ ‖denjoySimilarity c R z‖+|c| := by
    have h := norm_sub_le (denjoySimilarity c R z) (c : ℂ)
    have heq : denjoySimilarity c R z-(c : ℂ)=R • z := by simp [denjoySimilarity]
    rw [heq,norm_smul,Real.norm_of_nonneg hR.le,Complex.norm_real,Real.norm_eq_abs] at h
    exact h
  have hb := (div_le_iff₀ hR).mp hz
  nlinarith

theorem denjoySimilarity_positive_potential {K : Set ℝ} {g : ℂ → ℝ}
    (hc : Continuous g) (hh : HarmonicOnNhd g (realCarrier K)ᶜ)
    (hp : ∀z ∈ (realCarrier K)ᶜ, 0 < g z) (hz : ∀z ∈ realCarrier K, g z=0)
    (c : ℝ) {R : ℝ} (hR : 0 < R) :
    Continuous (g ∘ denjoySimilarity c R) ∧
      HarmonicOnNhd (g ∘ denjoySimilarity c R) (realCarrier (denjoyScaledCarrier K c R))ᶜ ∧
      (∀z ∈ (realCarrier (denjoyScaledCarrier K c R))ᶜ, 0 < g (denjoySimilarity c R z)) ∧
      (∀z ∈ realCarrier (denjoyScaledCarrier K c R), g (denjoySimilarity c R z)=0) := by
  refine ⟨hc.comp (continuous_denjoySimilarity c R),?_,?_,?_⟩
  · intro z hz'
    exact (harmonicAt_comp_const_add_smul_iff (c : ℂ) hR.ne').mpr
      (hh _ (fun h => hz' ((denjoySimilarity_mem_carrier_iff c hR z).mp h)))
  · exact fun z hz' => hp _ (fun h => hz' ((denjoySimilarity_mem_carrier_iff c hR z).mp h))
  · exact fun z hz' => hz _ ((denjoySimilarity_mem_carrier_iff c hR z).mpr hz')

#print axioms tendsto_denjoySimilarity_cobounded
#print axioms denjoySimilarity_positive_potential

end Cantor.InverseSpectral.DirectCauchy
