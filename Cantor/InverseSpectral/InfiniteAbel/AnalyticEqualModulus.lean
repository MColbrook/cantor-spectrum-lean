module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Analytic.Basic

/-! # Exact phase uniqueness for holomorphic functions of the same modulus

The quotient is holomorphic and has constant norm one. The canonical
complex maximum-modulus theorem makes it an actual constant phase on
the connected open domain. This will glue local Green-factor germs to
the normalized factor already constructed on the upper half-plane.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Set

theorem analytic_equal_modulus_eq_unit_mul {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsPreconnected U) (hne : U.Nonempty) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hg0 : ∀ z ∈ U, g z ≠ 0) (hnorm : ∀ z ∈ U, ‖f z‖ = ‖g z‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ U, f z = c*g z := by
  let q : ℂ → ℂ := fun z => f z/g z
  have hq : DifferentiableOn ℂ q U :=
    hf.differentiableOn.div hg.differentiableOn hg0
  have hqnorm : ∀ z ∈ U, ‖q z‖ = 1 := by
    intro z hz
    change ‖f z/g z‖ = 1
    rw [norm_div, hnorm z hz, div_self (norm_ne_zero_iff.mpr (hg0 z hz))]
  obtain ⟨z₀, hz₀⟩ := hne
  have hmax : IsMaxOn (norm ∘ q) U z₀ := by
    intro z hz
    change ‖q z‖ ≤ ‖q z₀‖
    rw [hqnorm z hz, hqnorm z₀ hz₀]
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hconn hU hq hz₀ hmax
  refine ⟨q z₀, hqnorm z₀ hz₀, fun z hz => ?_⟩
  have heq : f z/g z = q z₀ := hconst hz
  exact (div_eq_iff (hg0 z hz)).mp heq

#print axioms analytic_equal_modulus_eq_unit_mul

end Cantor.InverseSpectral.InfiniteAbel
