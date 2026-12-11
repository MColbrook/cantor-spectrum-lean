module

public import Cantor.Operators.CanonicalSpectrumBridge
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Herglotz

/-!
# Actual spectral measures and pure absolute continuity

These definitions use the constructed canonical spectral PVM of the already
proved self-adjoint continuum Schrödinger operator. Pure absolute continuity
means absolute continuity of every actual diagonal spectral measure with
respect to real Lebesgue measure. It is a property to prove, not a supplied
measure, a surrogate scalar set, or an assumption in an existence theorem.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory
open scoped InnerProductSpace BoundedContinuousFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Pure absolute continuity of an actual self-adjoint operator's PVM. -/
def IsPurelyAbsolutelyContinuous (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) : Prop :=
  ∀ f : H, (A.spectralPVM hA).diag f ≪ (volume : Measure ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The genuine finite positive spectral measure of a continuum L² vector. -/
def schrodingerSpectralMeasure (V : E →ᵇ ℝ) (f : L2Space E) : Measure ℝ :=
  ((schrodinger V).spectralPVM (schrodinger_isSelfAdjoint E V)).diag f

/-- The actual continuum Schrödinger operator has purely absolutely continuous
spectrum when every one of its genuine spectral measures is Lebesgue-absolutely
continuous. -/
def HasPurelyAbsolutelyContinuousSpectrum (V : E →ᵇ ℝ) : Prop :=
  IsPurelyAbsolutelyContinuous (schrodinger V) (schrodinger_isSelfAdjoint E V)

theorem hasPurelyAbsolutelyContinuousSpectrum_iff (V : E →ᵇ ℝ) :
    HasPurelyAbsolutelyContinuousSpectrum V ↔
      ∀ f : L2Space E, schrodingerSpectralMeasure V f ≪ (volume : Measure ℝ) := Iff.rfl

end Cantor.Operators

#print axioms Cantor.Operators.schrodingerSpectralMeasure
#print axioms Cantor.Operators.HasPurelyAbsolutelyContinuousSpectrum
