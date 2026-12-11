module

public import Cantor.InverseSpectral.DirectCauchy.FiniteCauchyMoment.MaximalMeasurability
public import Cantor.InverseSpectral.DirectCauchy.FiniteCauchyMoment.WeakMoment
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Actual cone moments pass from pointwise convergent harmonic translates

Each fixed cone point gives a lower bound for the limiting lower envelope
of the approximating suprema. Taking the actual supremum and applying
Fatou's lemma passes a uniform moment bound without assuming uniform
boundary convergence or finite suprema everywhere.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Set TauCeti UpperHalfPlane
open scoped Topology ENNReal

theorem nontangential_rpow_le_liminf_of_pointwise_convergent
    {U : ℕ→ℂ→ℝ} {u : ℂ→ℝ} {alpha : ℝ} {height : ℝ≥0∞}
    (hconv : ∀z∈upperHalfPlaneSet,Tendsto (fun n => U n z) atTop (𝓝 (u z)))
    {r : ℝ} (hr : 0<r) (t : ℝ) :
    (nontangentialMaximalFunction alpha height u t)^r≤
      liminf (fun n => (nontangentialMaximalFunction alpha height (U n) t)^r) atTop := by
  apply (ENNReal.le_rpow_inv_iff hr).mp
  apply nontangentialMaximalFunction_le_iff.mpr
  intro z hz
  apply (ENNReal.le_rpow_inv_iff hr).mpr
  have hzH : z∈upperHalfPlaneSet := (mem_nontangentialCone.mp hz).1
  have hlim : Tendsto (fun n => ‖U n z‖ₑ^r) atTop (𝓝 (‖u z‖ₑ^r)) :=
    ENNReal.continuous_rpow_const.continuousAt.tendsto.comp (hconv z hzH).enorm
  have hle := Filter.liminf_le_liminf (f:=atTop) (Eventually.of_forall (fun n =>
    ENNReal.rpow_le_rpow (le_nontangentialMaximalFunction (u:=U n) hz) hr.le))
  rw [hlim.liminf_eq] at hle
  exact hle

theorem lintegral_nontangential_rpow_le_of_pointwise_convergent
    (mu : Measure ℝ) {U : ℕ→ℂ→ℝ} {u : ℂ→ℝ} {alpha : ℝ} {height : ℝ≥0∞}
    (hconv : ∀z∈upperHalfPlaneSet,Tendsto (fun n => U n z) atTop (𝓝 (u z)))
    {r : ℝ} (hr : 0<r) {B : ℝ≥0∞}
    (hbound : ∀n,(∫⁻t,(nontangentialMaximalFunction alpha height (U n) t)^r∂mu)≤B) :
    (∫⁻t,(nontangentialMaximalFunction alpha height u t)^r∂mu)≤B := by
  calc
    _≤∫⁻t,liminf (fun n => (nontangentialMaximalFunction alpha height (U n) t)^r) atTop∂mu :=
      lintegral_mono (nontangential_rpow_le_liminf_of_pointwise_convergent hconv hr)
    _≤liminf (fun n => ∫⁻t,(nontangentialMaximalFunction alpha height (U n) t)^r∂mu) atTop :=
      lintegral_liminf_le (fun n => (measurable_actual_nontangential_maximum alpha height (U n)).pow_const r)
    _≤B := by
      have h := Filter.liminf_le_liminf (f:=atTop) (Eventually.of_forall hbound)
      simpa only [Filter.liminf_const] using h

#print axioms nontangential_rpow_le_liminf_of_pointwise_convergent
#print axioms lintegral_nontangential_rpow_le_of_pointwise_convergent

end Cantor.InverseSpectral.DirectCauchy
