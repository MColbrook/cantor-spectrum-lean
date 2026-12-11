module

public import Cantor.Operators.FreeSelfAdjoint

/-!
# Identification with the maximal distributional Laplacian domain

The canonical Fourier/Bessel H² domain is exactly the set of L² functions
whose distributional Laplacian belongs to L². This verifies the standard
maximal distributional description of the actual continuum operator domain.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open TemperedDistribution
open scoped SchwartzMap Laplacian BoundedContinuousFunction

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem besselPotential_two_from_laplacian (u : 𝓢'(E, ℂ)) :
    besselPotential E ℂ 2 u =
      u + (((2 * Real.pi) ^ 2)⁻¹ : ℝ) • (-Δ u) := by
  let c : ℝ := (2 * Real.pi) ^ 2
  have hc : c ≠ 0 := by dsimp [c]; positivity
  rw [negative_laplacian_eq_besselPotential]
  change besselPotential E ℂ 2 u = u + c⁻¹ • (c • (besselPotential E ℂ 2 u - u))
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  abel

/-- The chosen H² domain is exactly the maximal distributional negative
Laplacian domain in actual complex L². -/
theorem mem_h2Domain_iff_laplacian_in_L2 (f : L2Space E) :
    f ∈ h2Domain E ↔
      ∃ g : L2Space E, toDistribution E g = -Δ (toDistribution E f) := by
  constructor
  · intro hf
    exact exists_negativeLaplacian E ⟨f, hf⟩
  · rintro ⟨g, hg⟩
    change ∃ k : L2Space E,
      besselPotential E ℂ 2 (toDistribution E f) = toDistribution E k
    refine ⟨f + (((2 * Real.pi) ^ 2)⁻¹ : ℝ) • g, ?_⟩
    rw [map_add, (toDistribution E).map_smul_of_tower, hg]
    exact besselPotential_two_from_laplacian E (toDistribution E f)

/-- A graph pair of the actual negative Laplacian is characterized solely by
the genuine distributional differential equation and L² membership. -/
theorem freeLaplacian_graph_iff (f g : L2Space E) :
    (∃ hf : f ∈ (freeLaplacian E).domain, freeLaplacian E ⟨f, hf⟩ = g) ↔
      toDistribution E g = -Δ (toDistribution E f) := by
  constructor
  · rintro ⟨hf, rfl⟩
    exact freeLaplacian_distribution_action E ⟨f, hf⟩
  · intro hg
    have hf := (mem_h2Domain_iff_laplacian_in_L2 E f).mpr ⟨g, hg⟩
    refine ⟨hf, ?_⟩
    exact negativeLaplacian_unique E ⟨f, hf⟩ g hg

/-- The actual Schrödinger graph is exactly the maximal L² distributional
graph of −Δ+V; no extra regularity or boundary condition is hypothesized. -/
theorem schrodinger_graph_iff (V : E →ᵇ ℝ) (f g : L2Space E) :
    (∃ hf : f ∈ (schrodinger V).domain, schrodinger V ⟨f, hf⟩ = g) ↔
      toDistribution E g = -Δ (toDistribution E f) +
        toDistribution E (potentialOp V f) := by
  constructor
  · rintro ⟨hf, rfl⟩
    exact schrodinger_distribution_action V ⟨f, hf⟩
  · intro hg
    have hL : toDistribution E (g - potentialOp V f) =
        -Δ (toDistribution E f) := by
      rw [map_sub, hg, add_sub_cancel_right]
    have hf := (mem_h2Domain_iff_laplacian_in_L2 E f).mpr ⟨g - potentialOp V f, hL⟩
    refine ⟨hf, ?_⟩
    apply toDistribution_injective E
    rw [schrodinger_distribution_action]
    exact hg.symm

end Cantor.Operators

#print axioms Cantor.Operators.mem_h2Domain_iff_laplacian_in_L2
#print axioms Cantor.Operators.freeLaplacian_graph_iff
#print axioms Cantor.Operators.schrodinger_graph_iff
