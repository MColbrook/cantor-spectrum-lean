module

public import Cantor.InverseSpectral.Realization.CayleyAbsoluteContinuity
public import TauCeti.Analysis.Complex.Pick.Herglotz.Basic

/-! # Exact absolutely continuous Nevanlinna representation from circle data -/

@[expose] public section

namespace Cantor.InverseSpectral.Realization

open Complex MeasureTheory Metric Set Filter TauCeti
open scoped Real Topology ENNReal

/-- Transport a constructed absolutely continuous circle representation to
the exact real-line subtracted-resolvent representation. -/
theorem exists_absolutelyContinuous_nevanlinna_of_circle
    {F G : ℂ → ℂ} {mu : Measure Circle} [IsFiniteMeasure mu]
    (hAC : mu≪normalizedCircleMeasure)
    (hrep : ∀ w∈ball (0 : ℂ) 1, F w=mu.herglotzTransform w+(F 0).im*I)
    (hFvalue : ∀ z∈UpperHalfPlane.upperHalfPlaneSet, F ((z-I)/(z+I)) = -I*G z) :
    ∃ (a b : ℝ) (nu : Measure ℝ), 0≤b ∧ IsPoissonFinite nu ∧ nu≪volume ∧
      ∀ z∈UpperHalfPlane.upperHalfPlaneSet,
        G z = (a : ℂ)+(b : ℂ)*z+∫ t, subtractedResolventKernel z t ∂nu := by
  let nu := mu.cayleyPushforward.withDensity (fun x : ℝ => ENNReal.ofReal (1+x^2))
  have hPF : IsPoissonFinite nu := by
    rw [isPoissonFinite_iff_lintegral_lt_top, Measure.lintegral_inv_one_add_sq_withDensity]
    exact measure_lt_top _ _
  refine ⟨-(F 0).im, mu.real {1}, nu, measureReal_nonneg, hPF,
    weighted_cayleyPushforward_absolutelyContinuous hAC, ?_⟩
  intro z hz
  have hw := bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz
  have hrot : G z = I*mu.herglotzTransform ((z-I)/(z+I))-(F 0).im := by
    calc
      _ = I*F ((z-I)/(z+I)) := by
        rw [hFvalue z hz]
        simp [← mul_assoc]
      _ = _ := by
        rw [hrep _ hw, mul_add]
        have hc : I*((((F 0).im : ℝ) : ℂ)*I) = -(((F 0).im : ℝ) : ℂ) := by
          rw [mul_left_comm I _ I, I_mul_I]
          simp
        rw [hc]
        ring
  rw [hrot, I_mul_herglotzTransform_cayley_eq mu hz]
  change (mu.real {1} : ℂ)*z+(∫ x, nevanlinnaKernel z x ∂mu.cayleyPushforward)-(F 0).im =
    (-(F 0).im : ℝ)+(mu.real {1} : ℂ)*z+∫ t, subtractedResolventKernel z t ∂nu
  rw [show (∫ t, subtractedResolventKernel z t ∂nu)=
      ∫ x, nevanlinnaKernel z x ∂mu.cayleyPushforward from
        Measure.integral_subtractedResolventKernel_withDensity _ (ne_of_gt hz)]
  push_cast
  ring

#print axioms exists_absolutelyContinuous_nevanlinna_of_circle

end Cantor.InverseSpectral.Realization
