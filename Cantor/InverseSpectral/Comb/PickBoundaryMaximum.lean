module

public import Cantor.InverseSpectral.Comb.ContinuousBoundaryIntegral
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.PositiveHarmonic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.VagueLimit
public import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # A genuine boundary maximum principle for a sublinear Pick map

Canonical positive-harmonic representation and actual vague convergence
identify the boundary measure with its continuous boundary density.
The actual imaginary-axis limit removes the linear term. The ordinary
Poisson kernel then propagates the boundary bound to the half-plane.
No bounded-interior conclusion or absence of singular measure is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Complex Filter MeasureTheory Metric Set TauCeti UpperHalfPlane InnerProductSpace
open scoped Topology CompactlySupported ENNReal

theorem poisson_measure_eq_continuous_boundary_density {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hpos : ∀ z ∈ upperHalfPlaneSet, 0 < (F z).im) {L : ℝ}
    (hbound : ∀ x : ℝ, (F (x:ℂ)).im ≤ L)
    {nu : Measure ℝ} (hnu : IsPoissonFinite nu) {c : ℝ}
    (hrep : ∀ z ∈ upperHalfPlaneSet,
      (F z).im = c*z.im + upperHalfPlanePoissonIntegral nu z) :
    nu = volume.withDensity (fun x : ℝ => ENNReal.ofReal (F (x:ℂ)).im) := by
  let w : ℝ → ℝ := fun x => (F (x:ℂ)).im
  have hwc : Continuous w :=
    Complex.continuous_im.comp (hFc.comp_continuous Complex.continuous_ofReal (by simp))
  have hw0 (x : ℝ) : 0 ≤ w x := im_nonneg_on_closed_of_im_pos hFc hpos (x:ℂ) (by simp)
  have hL : 0 ≤ L := (hw0 0).trans (hbound 0)
  let nu0 : Measure ℝ := volume.withDensity (fun x : ℝ => ENNReal.ofReal (w x))
  letI : IsFiniteMeasureOnCompacts nu0 := ⟨fun K hK => by
    have hle : nu0 K ≤ ENNReal.ofReal L * volume K := by
      dsimp only [nu0]
      rw [withDensity_apply _ hK.measurableSet]
      calc
        _ ≤ ∫⁻ x in K, ENNReal.ofReal L :=
          lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hbound x))
        _ = _ := by simp
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)⟩
  letI : IsFiniteMeasureOnCompacts nu := hnu.isFiniteMeasureOnCompacts
  change nu = nu0
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro phi
  have hleft := tendsto_integral_mul_of_eq_mul_im_add_upperHalfPlanePoissonIntegral
    hnu hrep phi.continuous phi.hasCompactSupport
  have hright := tendsto_compact_test_boundary_integral hFc phi
  have hi := tendsto_nhds_unique hleft hright
  have hnu0 : (∫ x, phi x ∂nu0) = ∫ x : ℝ, phi x*(F (x:ℂ)).im := by
    dsimp only [nu0]
    rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hwc.measurable.aemeasurable
      (Eventually.of_forall hw0)]
    simp only [smul_eq_mul,w,mul_comm]
  exact hi.trans hnu0.symm

theorem pick_im_le_of_bounded_boundary_and_sublinear_axis {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hpos : ∀ z ∈ upperHalfPlaneSet, 0 < (F z).im) {L : ℝ}
    (hbound : ∀ x : ℝ, (F (x:ℂ)).im ≤ L)
    (haxis : Tendsto (fun y : ℝ => (F ((y:ℂ)*I)).im/y) atTop (𝓝 0)) :
    ∀ z ∈ upperHalfPlaneSet, (F z).im ≤ L := by
  have hu : HarmonicOnNhd (fun z => (F z).im) upperHalfPlaneSet := by
    intro z hz
    exact ((hFd.analyticOnNhd isOpen_upperHalfPlaneSet) z hz).harmonicAt_im
  obtain ⟨c,nu,hc,hnu,hrep⟩ := exists_eq_mul_im_add_upperHalfPlanePoissonIntegral hu
    (fun z hz => (hpos z hz).le)
  have hc0 : c = 0 := tendsto_nhds_unique
    (tendsto_div_of_eq_mul_im_add_upperHalfPlanePoissonIntegral hrep) haxis
  have hnu0 := poisson_measure_eq_continuous_boundary_density hFc hpos hbound hnu hrep
  have hw0 (x : ℝ) : 0 ≤ (F (x:ℂ)).im :=
    im_nonneg_on_closed_of_im_pos hFc hpos (x:ℂ) (by simp)
  have hwm : Measurable (fun x : ℝ => (F (x:ℂ)).im) :=
    (Complex.continuous_im.comp (hFc.comp_continuous Complex.continuous_ofReal (by simp))).measurable
  have hL : 0 ≤ L := (hw0 0).trans (hbound 0)
  intro z hz
  rw [hrep z hz,hc0,zero_mul,zero_add,hnu0,upperHalfPlanePoissonIntegral_def,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hwm.aemeasurable (Eventually.of_forall hw0)]
  simp only [smul_eq_mul]
  have hk : Integrable (upperHalfPlanePoissonKernel z) :=
    isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel z
  have hkw : Integrable (fun x : ℝ => (F (x:ℂ)).im*upperHalfPlanePoissonKernel z x) := by
    simpa only [mul_comm] using hk.mul_bdd hwm.aestronglyMeasurable
      (Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hw0 x)]
        exact hbound x))
  calc
    _ ≤ ∫ x : ℝ, L*upperHalfPlanePoissonKernel z x :=
      integral_mono hkw (hk.const_mul L) (fun x =>
        mul_le_mul_of_nonneg_right (hbound x) (upperHalfPlanePoissonKernel_nonneg hz.le x))
    _ = L := by rw [integral_const_mul,integral_upperHalfPlanePoissonKernel hz,mul_one]

#print axioms poisson_measure_eq_continuous_boundary_density
#print axioms pick_im_le_of_bounded_boundary_and_sublinear_axis

end Cantor.InverseSpectral.Comb
