module

public import Cantor.InverseSpectral.DirectCauchy.TestMeasure.TestToSet
public import Cantor.InverseSpectral.DirectCauchy.TestMeasure.RelativeA1
public import Cantor.InverseSpectral.DirectCauchy.RelativeA1HigherIntegrability

/-! # Literal harmonic test domination gives an actual A1 and Lp density

This is the measure-theory implication from the exact continuous tests.
It constructs and identifies the density, removes all singular mass,
and applies the independently proved relative-A1 Gehring gain. The
harmonic/PDE origin of the test inequality is a separate application.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

theorem exists_density_relativeA1_of_ball_test_domination {K : Set ℝ}
    (hK : IsCompact K) (mu : Measure ℝ) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ x ∂mu, x ∈ K) {C kappa : ℝ} (hC : 0 < C) (hkappa : 0 < kappa)
    (hden : ∀ c ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 →
      kappa*r ≤ volume.real (K ∩ ball c r))
    (htest : HasBallTestDomination K mu C) :
    mu ≪ volume ∧ ∃ w : ℝ → ℝ, Measurable w ∧ Integrable w ∧ (∀ t, 0 ≤ w t) ∧
      (∀ t ∉ K, w t = 0) ∧ volume.withDensity (fun t => ENNReal.ofReal (w t)) = mu ∧
      HasRelativeA1Bound K w (C/kappa) := by
  have hd := ball_measure_domination_of_test_domination hK mu hC.le htest
  exact ⟨absolutelyContinuous_of_ball_measure_domination hK.measurableSet hmu hC hkappa hden hd,
    exists_density_relativeA1_of_ball_measure_domination hK.measurableSet mu hmu hC hkappa hden hd⟩

theorem exists_density_memLp_of_ball_test_domination {K : Set ℝ}
    (hK : IsCompact K) (mu : Measure ℝ) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ x ∂mu, x ∈ K) {C kappa : ℝ} (hC : 0 < C) (hkappa : 0 < kappa)
    (hden : ∀ c ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 →
      kappa*r ≤ volume.real (K ∩ ball c r))
    (htest : HasBallTestDomination K mu C) :
    mu ≪ volume ∧ ∃ (w : ℝ → ℝ) (p : ℝ), Measurable w ∧ Integrable w ∧
      (∀ t, 0 ≤ w t) ∧ (∀ t ∉ K, w t = 0) ∧
      volume.withDensity (fun t => ENNReal.ofReal (w t)) = mu ∧
      HasRelativeA1Bound K w (C/kappa) ∧ 1 < p ∧ MemLp w (ENNReal.ofReal p) := by
  obtain ⟨hac,w,hwm,hwi,hw0,hwK,hrepr,hA1⟩ :=
    exists_density_relativeA1_of_ball_test_domination hK mu hmu hC hkappa hden htest
  obtain ⟨p,hp,hwp⟩ := relativeA1_actual_memLp_gain hK hwm hwi.locallyIntegrable hw0 hwK
    (div_nonneg hC.le hkappa.le) hA1 hkappa hden
  exact ⟨hac,w,p,hwm,hwi,hw0,hwK,hrepr,hA1,hp,hwp⟩

#print axioms exists_density_relativeA1_of_ball_test_domination
#print axioms exists_density_memLp_of_ball_test_domination

end Cantor.InverseSpectral.DirectCauchy
