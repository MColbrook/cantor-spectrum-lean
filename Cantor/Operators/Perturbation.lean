module

public import Cantor.Operators.FreeSelfAdjoint

/-!
# The actual operator change under uniform changes of the potential

The estimates compare the differential operators on their common genuine
H² domain. Their difference is bounded multiplication with its exact
supremum-norm bound. This is an operator estimate, prior to any spectral
continuity or periodic approximation theorem.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory
open scoped BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem potentialOp_sub (V W : E →ᵇ ℝ) :
    potentialOp (V - W) = potentialOp V - potentialOp W := by
  apply ContinuousLinearMap.ext
  intro f
  change potentialOp (V - W) f = potentialOp V f - potentialOp W f
  apply Lp.ext
  filter_upwards [potentialOp_ae (V - W) f, potentialOp_ae V f,
    potentialOp_ae W f, Lp.coeFn_sub (potentialOp V f) (potentialOp W f)]
      with x hVW hV hW hsub
  rw [hVW, hsub]
  simp [hV, hW, sub_mul]

/-- Uniform perturbation of a bounded real potential bounds the actual
operator-norm change of its multiplication operator. -/
theorem potentialOp_sub_norm_le (V W : E →ᵇ ℝ) :
    ‖potentialOp V - potentialOp W‖ ≤ ‖V - W‖ := by
  rw [← potentialOp_sub]
  exact potentialOp_norm_le (V - W)

/-- Changing the potential is exactly bounded perturbation of the genuine
partial Schrödinger operator, including equality of the domains. -/
theorem schrodinger_eq_bounded_perturbation (V W : E →ᵇ ℝ) :
    schrodinger V = (potentialOp (V - W)).toLinearMap +ᵥ schrodinger W := by
  apply LinearPMap.ext (f := schrodinger V)
    (g := (potentialOp (V - W)).toLinearMap +ᵥ schrodinger W) rfl
  intro x hf hg
  change negativeLaplacian E (⟨x, hf⟩ : h2Domain E) + potentialOp V x =
    potentialOp (V - W) x +
      (negativeLaplacian E (⟨x, hg⟩ : h2Domain E) + potentialOp W x)
  rw [potentialOp_sub, sub_apply]
  abel

theorem schrodinger_sub_action (V W : E →ᵇ ℝ) (f : h2Domain E) :
    schrodinger V ⟨f.1, f.2⟩ - schrodinger W ⟨f.1, f.2⟩ =
      potentialOp (V - W) f.1 := by
  change (negativeLaplacian E f + potentialOp V f.1) -
    (negativeLaplacian E f + potentialOp W f.1) = potentialOp (V - W) f.1
  rw [potentialOp_sub, sub_apply]
  abel

/-- The actual continuum differential operators differ on their exact common
H² domain by at most the uniform potential change. -/
theorem schrodinger_sub_action_norm_le (V W : E →ᵇ ℝ) (f : h2Domain E) :
    ‖schrodinger V ⟨f.1, f.2⟩ - schrodinger W ⟨f.1, f.2⟩‖ ≤
      ‖V - W‖ * ‖f.1‖ := by
  rw [schrodinger_sub_action]
  exact potentialOp_apply_norm_le (V - W) f.1

end Cantor.Operators

#print axioms Cantor.Operators.potentialOp_sub_norm_le
#print axioms Cantor.Operators.schrodinger_eq_bounded_perturbation
#print axioms Cantor.Operators.schrodinger_sub_action_norm_le
