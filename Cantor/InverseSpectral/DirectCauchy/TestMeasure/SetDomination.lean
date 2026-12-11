module

public import Cantor.InverseSpectral.DirectCauchy.RelativeA1Ball
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import TauCeti.MeasureTheory.Integral.CompactlySupported
public import TauCeti.MeasureTheory.Integral.Lebesgue.CompactlySupported

/-! # Literal test and set domination for a compact carrier

These are intermediate measure-theoretic hypotheses, to be discharged by
the actual harmonic comparison. They do not assert absolute continuity
or introduce it as a premise. The measure form quantifies over every
measurable subset of each actual ball.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set
open scoped Topology CompactlySupported

def HasBallTestDomination (K : Set ℝ) (mu : Measure ℝ) (C : ℝ) : Prop :=
  ∀ c ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∀ f g : C_c(ℝ, ℝ), (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
      tsupport f ⊆ ball c r → tsupport g ⊆ ball c r →
      (∫ x, g x ∂mu) * (∫ x in K, f x) ≤ C*r*(∫ x, f x ∂mu)

def HasBallMeasureDomination (K : Set ℝ) (mu : Measure ℝ) (C : ℝ) : Prop :=
  ∀ c ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∀ F : Set ℝ, MeasurableSet F → F ⊆ ball c r →
      mu.real (ball c r) * volume.real (K ∩ F) ≤ C*r*mu.real F

#print axioms HasBallTestDomination
#print axioms HasBallMeasureDomination

end Cantor.InverseSpectral.DirectCauchy
