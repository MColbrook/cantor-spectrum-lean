module

public import Cantor.Operators.SpectralMeasure
public import Cantor.TensorSpectrum.DenseAC
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Actual pure AC from continuous compactly supported forcing classes

The genuine L² density theorem and the coordinator's already proved arbitrary
PVM dense-span theorem are reused. Null projections vanish on the dense class
and then on the entire Hilbert space; pure AC quantifies over every vector.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem spectralPVM_pureAC_of_continuous_compact_forcing
    (A : L2Space E →ₗ.[ℂ] L2Space E) (hA : IsSelfAdjoint A)
    (hAC : ∀ f : E → ℂ, Continuous f → HasCompactSupport f →
      ∀ fL : L2Space E, fL =ᵐ[volume] f → (A.spectralPVM hA).diag fL ≪ (volume:Measure ℝ)) :
    ∀ fL : L2Space E, (A.spectralPVM hA).diag fL ≪ (volume:Measure ℝ) := by
  let S : Set (L2Space E) := {fL | ∃ f : E → ℂ,
    Continuous f ∧ HasCompactSupport f ∧ fL =ᵐ[volume] f}
  have hDense : Dense S := Lp.dense_setOf_continuous_hasCompactSupport
    (p := 2) (μ := (volume:Measure E)) (E := ℂ) ENNReal.ofNat_ne_top
  apply Cantor.TensorSpectrum.absolutelyContinuous_of_dense_span (A.spectralPVM hA) volume
  · apply top_unique
    intro x _
    exact closure_mono (Submodule.subset_span) (hDense x)
  · rintro fL ⟨f,hfc,hfs,hfae⟩
    exact hAC f hfc hfs fL hfae

theorem schrodinger_pureAC_of_continuous_compact_forcing (V : E →ᵇ ℝ)
    (hAC : ∀ f : E → ℂ, Continuous f → HasCompactSupport f →
      ∀ fL : L2Space E, fL =ᵐ[volume] f → schrodingerSpectralMeasure V fL ≪ (volume:Measure ℝ)) :
    HasPurelyAbsolutelyContinuousSpectrum V := by
  exact spectralPVM_pureAC_of_continuous_compact_forcing E (schrodinger V)
    (schrodinger_isSelfAdjoint E V) hAC

end Cantor.Operators

#print axioms Cantor.Operators.spectralPVM_pureAC_of_continuous_compact_forcing
#print axioms Cantor.Operators.schrodinger_pureAC_of_continuous_compact_forcing
