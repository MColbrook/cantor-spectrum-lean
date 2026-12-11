module

public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.PickFiniteTrace
public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.PickPowerMajorant
public import Cantor.InverseSpectral.InfiniteAbel.CompactCauchy

/-! # Actual Cauchy transforms of arbitrary positive finite nonzero measures

The measure may be singular. Canonical off-real differentiation and the
already proved strict imaginary-part theorem produce the actual Pick
facts. The generic reciprocal Fatou and square-root majorant constructions
then apply. The conclusion is on the upper half-plane and does not assert
a global Denjoy harmonic majorant.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy.CauchyTransform

open Complex Filter InnerProductSpace MeasureTheory Set TauCeti
open UpperHalfPlane (upperHalfPlaneSet)
open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem differentiableOn_finite_measure_cauchy (nu : Measure ℝ) [IsFiniteMeasure nu] :
    DifferentiableOn ℂ (resolventTransform nu) upperHalfPlaneSet := by
  intro z hz
  exact (hasDerivAt_resolventTransform_of_im_ne_zero (μ:=nu) (ne_of_gt hz)).differentiableAt.differentiableWithinAt

theorem exists_actual_finite_measure_cauchy_trace (nu : Measure ℝ) [IsFiniteMeasure nu]
    (hnu : nu≠0) :
    ∃f : ℝ → ℂ,AEStronglyMeasurable f volume ∧
      ∀ᵐx : ℝ,∀α : ℝ,Tendsto (resolventTransform nu)
        (nontangentialFilter α x) (𝓝 (f x)) := by
  apply ae_exists_finite_nontangential_trace_of_pick (differentiableOn_finite_measure_cauchy nu)
  exact fun z hz => im_resolventTransform_pos_of_upper hnu hz

theorem exists_actual_finite_measure_cauchy_power_majorant (nu : Measure ℝ)
    [IsFiniteMeasure nu] (hnu : nu≠0) :
    ∃U : ℂ → ℝ,HarmonicOnNhd U upperHalfPlaneSet ∧
      (∀z∈upperHalfPlaneSet,0<U z) ∧
      ∀z∈upperHalfPlaneSet,‖resolventTransform nu z‖^(1/2:ℝ)≤U z := by
  apply exists_actual_upper_pick_power_majorant (differentiableOn_finite_measure_cauchy nu)
  exact fun z hz => im_resolventTransform_pos_of_upper hnu hz

#print axioms differentiableOn_finite_measure_cauchy
#print axioms exists_actual_finite_measure_cauchy_trace
#print axioms exists_actual_finite_measure_cauchy_power_majorant

end Cantor.InverseSpectral.DirectCauchy.CauchyTransform
