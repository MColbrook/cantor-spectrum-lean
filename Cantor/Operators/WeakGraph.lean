module

public import Cantor.Operators.MaximalDomain

/-! The complete ordinary weak differential graph of the genuine H²-domain
Schrödinger operator. Potential multiplication is explicit inside actual
Lebesgue pairings, suitable for a separately specified Challenge definition. -/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory TemperedDistribution
open scoped BoundedContinuousFunction SchwartzMap Laplacian

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem toDistribution_apply_eq_integral (f : L2Space E) (phi : 𝓢(E,ℂ)) :
    toDistribution E f phi = ∫ x, phi x * f x := by
  change Lp.toTemperedDistribution f phi = _
  rw [Lp.toTemperedDistribution_apply]
  rfl

theorem toDistribution_potentialOp_apply (V : E →ᵇ ℝ) (f : L2Space E) (phi : 𝓢(E,ℂ)) :
    toDistribution E (potentialOp V f) phi = ∫ x, ((V x : ℂ)*phi x)*f x := by
  rw [toDistribution_apply_eq_integral]
  apply integral_congr_ae
  filter_upwards [potentialOp_ae V f] with x hx
  rw [hx]
  ring

theorem schrodinger_distribution_pairing (V : E →ᵇ ℝ) (f : L2Space E) (phi : 𝓢(E,ℂ)) :
    (-Δ (toDistribution E f) + toDistribution E (potentialOp V f)) phi =
      -(∫ x, (Δ phi) x * f x) + ∫ x, ((V x : ℂ)*phi x)*f x := by
  change -(Δ (toDistribution E f)) phi + toDistribution E (potentialOp V f) phi = _
  rw [TemperedDistribution.laplacian_apply_apply, toDistribution_apply_eq_integral,
    toDistribution_potentialOp_apply]

theorem schrodinger_weak_graph (V : E →ᵇ ℝ) (f g : L2Space E) :
    (f,g) ∈ (schrodinger V).graph ↔
      ∀ phi : 𝓢(E,ℂ),
        (∫ x, phi x * g x) = -(∫ x, (Δ phi) x * f x) +
          ∫ x, ((V x : ℂ)*phi x)*f x := by
  have hgraph : (f,g) ∈ (schrodinger V).graph ↔
      ∃ hf : f ∈ (schrodinger V).domain, schrodinger V ⟨f,hf⟩ = g := by
    constructor
    · intro h
      obtain ⟨x, rfl, rfl⟩ := (schrodinger V).mem_graph_iff.mp h
      exact ⟨x.2, rfl⟩
    · rintro ⟨hf, rfl⟩
      exact (schrodinger V).mem_graph ⟨f,hf⟩
  rw [hgraph, schrodinger_graph_iff E V f g]
  constructor
  · intro h phi
    have hp := congrArg (fun u : 𝓢'(E,ℂ) => u phi) h
    rw [toDistribution_apply_eq_integral, schrodinger_distribution_pairing] at hp
    exact hp
  · intro h
    ext phi
    rw [toDistribution_apply_eq_integral, schrodinger_distribution_pairing]
    exact h phi

end Cantor.Operators

#print axioms Cantor.Operators.schrodinger_distribution_pairing
#print axioms Cantor.Operators.schrodinger_weak_graph
