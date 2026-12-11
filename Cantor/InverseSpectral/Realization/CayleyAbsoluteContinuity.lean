module

public import Cantor.InverseSpectral.Realization.CircleDensity
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Cayley
public import TauCeti.Analysis.Complex.Pick.Nevanlinna
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import all TauCeti.Analysis.Complex.Pick.Nevanlinna

/-! # Absolute continuity under the actual boundary Cayley map

The reference measure is the angular measure defined in `CircleDensity`.
Its inverse Cayley image is absolutely continuous by the canonical exact
Cayley change-of-variables formula, applied to indicators of null sets.
-/

@[expose] public section

namespace Cantor.InverseSpectral.Realization

open Complex MeasureTheory Metric Set Filter TauCeti
open scoped Real Topology ENNReal

theorem normalizedCircle_inverseCayley_absolutelyContinuous :
    normalizedCircleMeasure.map (fun z : Circle => inverseCayleyCoord z) ≪
      (volume : Measure ℝ) := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hzero
  have hInv : Measurable (fun z : Circle => inverseCayleyCoord z) := by fun_prop
  rw [Measure.map_apply hInv hA]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp
  have hInt : (∫ z : Circle, A.indicator (fun _ => (1 : ℝ)) (inverseCayleyCoord z)
      ∂normalizedCircleMeasure)=0 := by
    calc
      _ = Real.circleAverage (fun w : ℂ => A.indicator (fun _ => (1 : ℝ))
          (inverseCayleyCoord w)) 0 1 := integral_normalizedCircleMeasure
      _ = ∫ x : ℝ, upperHalfPlanePoissonKernel I x • A.indicator (fun _ => (1 : ℝ)) x :=
        circleAverage_comp_inverseCayleyCoord _
      _ = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with x hx
        simp [hx]
  have heq : (fun z : Circle => A.indicator (fun _ => (1 : ℝ)) (inverseCayleyCoord z)) =
      ((fun z : Circle => inverseCayleyCoord z) ⁻¹' A).indicator 1 := by
    ext z
    by_cases hz : inverseCayleyCoord z∈A <;> simp [hz]
  rw [heq, integral_indicator_one (hInv hA)] at hInt
  simpa only [Measure.real_def, ENNReal.toReal_zero] using hInt

/-- Deleting the atom at infinity and pushing an absolutely continuous circle
measure through the boundary Cayley map preserves absolute continuity. -/
theorem cayleyPushforward_absolutelyContinuous {mu : Measure Circle}
    (hmu : mu≪normalizedCircleMeasure) : mu.cayleyPushforward ≪ (volume : Measure ℝ) := by
  rw [Measure.cayleyPushforward]
  exact ((Measure.restrict_le_self.absolutelyContinuous.trans hmu).map (by fun_prop)).trans
    normalizedCircle_inverseCayley_absolutelyContinuous

/-- The actual weighted real measure in the Nevanlinna representation is
absolutely continuous whenever the originating circle measure is. -/
theorem weighted_cayleyPushforward_absolutelyContinuous {mu : Measure Circle}
    (hmu : mu≪normalizedCircleMeasure) :
    (mu.cayleyPushforward.withDensity (fun x : ℝ => ENNReal.ofReal (1+x^2))) ≪
      (volume : Measure ℝ) :=
  (withDensity_absolutelyContinuous _ _).trans (cayleyPushforward_absolutelyContinuous hmu)

#print axioms normalizedCircle_inverseCayley_absolutelyContinuous
#print axioms cayleyPushforward_absolutelyContinuous
#print axioms weighted_cayleyPushforward_absolutelyContinuous

end Cantor.InverseSpectral.Realization
