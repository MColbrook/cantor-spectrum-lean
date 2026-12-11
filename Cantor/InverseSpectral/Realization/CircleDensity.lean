module

public import Cantor.InverseSpectral.Realization.RadialHerglotz
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import all TauCeti.MeasureTheory.Group.Circle

/-! # The reference arc measure and actual radial densities

The reference measure is the angular pushforward of normalized Lebesgue measure
on one full period. Its integral is the actual normalized circle average.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization

open Complex MeasureTheory Metric Set Filter TauCeti
open scoped Real Topology ENNReal

theorem map_withDensity_comp
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (mu : Measure X) {T : X → Y} (hT : Measurable T)
    {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (mu.withDensity (g ∘ T)).map T = (mu.map T).withDensity g := by
  ext A hA
  rw [Measure.map_apply hT hA, withDensity_apply _ (hT hA), withDensity_apply _ hA,
    ← lintegral_indicator hA, lintegral_map (hg.indicator hA) hT]
  rw [← lintegral_indicator (hT hA)]
  congr 1

/-- Normalized angular Lebesgue measure on the actual unit circle. -/
def normalizedCircleMeasure : Measure Circle :=
  ((ENNReal.ofReal ((2*Real.pi)⁻¹)) • volume.restrict (Ioc 0 (2*Real.pi))).map Circle.exp

theorem circleDensityMeasure_eq_normalized_withDensity
    (phi : ℂ → ℝ) (hphi : Measurable (fun z : Circle => phi z)) :
    circleDensityMeasure phi = normalizedCircleMeasure.withDensity (fun z => ENNReal.ofReal (phi z)) := by
  rw [normalizedCircleMeasure, ← map_withDensity_comp _ Circle.exp.continuous.measurable
    hphi.ennreal_ofReal, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  unfold circleDensityMeasure
  congr 1
  congr 1
  ext theta
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [← ENNReal.ofReal_mul (by positivity)]
  simp [Circle.coe_exp, circleMap]

theorem normalizedCircleMeasure_eq_circleDensityMeasure_one :
    normalizedCircleMeasure = circleDensityMeasure (fun _ => 1) := by
  rw [circleDensityMeasure_eq_normalized_withDensity _ measurable_const]
  simp only [ENNReal.ofReal_one]
  change normalizedCircleMeasure = normalizedCircleMeasure.withDensity 1
  rw [withDensity_one]

instance : IsFiniteMeasure normalizedCircleMeasure := by
  rw [normalizedCircleMeasure_eq_circleDensityMeasure_one]
  exact isFiniteMeasure_circleDensityMeasure (by fun_prop)

theorem integral_normalizedCircleMeasure {phi : ℂ → ℝ} :
    (∫ z : Circle, phi z ∂normalizedCircleMeasure) = Real.circleAverage phi 0 1 := by
  rw [normalizedCircleMeasure_eq_circleDensityMeasure_one]
  simpa only [one_smul] using integral_circleDensityMeasure
    (show AEStronglyMeasurable (fun _ : ℝ => (1 : ℝ))
      (volume.restrict (Ioc 0 (2*Real.pi))) from aestronglyMeasurable_const)
    (fun _ _ => zero_le_one) phi

#print axioms map_withDensity_comp
#print axioms circleDensityMeasure_eq_normalized_withDensity
#print axioms normalizedCircleMeasure_eq_circleDensityMeasure_one
#print axioms integral_normalizedCircleMeasure

end Cantor.InverseSpectral.Realization
