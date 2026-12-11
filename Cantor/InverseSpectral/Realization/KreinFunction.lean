module

public import TauCeti.Analysis.Complex.Pick.Herglotz.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The analytic Krein exponential construction

A positive phase measure bounded by real Lebesgue measure has a holomorphic
subtracted Cauchy integral with imaginary part between zero and pi. Its
exponential is therefore a genuine Pick/Herglotz function, with a unique
positive representing measure of finite weighted mass. The integral and
the representing measure are actual analytic constructions, not fields of
an assumed spectral realization.

Attribution: Tau Ceti's Poisson-kernel mass-one theorem, weighted Herglotz
kernel conversion and Herglotz representation; Mathlib's finite-measure
resolvent-transform differentiability and ordered Bochner integration.
Identifying the constructed function with a Schrödinger Green function is a
further inverse-spectral theorem and is not asserted in this module.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization

open Complex MeasureTheory Set TauCeti

/-- The weighted finite measure attached to a Poisson-finite phase measure. -/
def kreinWeightedMeasure (nu : Measure ℝ) : Measure ℝ :=
  nu.withDensity fun t => ENNReal.ofReal (1+t^2)⁻¹

/-- The actual subtracted Cauchy integral of the phase measure. -/
def kreinLogarithm (nu : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ t, subtractedResolventKernel z t ∂nu

/-- The actual exponential of the phase integral. A positive scalar
normalization can later set the high-energy Green-function asymptotic. -/
def kreinFunction (nu : Measure ℝ) (z : ℂ) : ℂ :=
  Complex.exp (kreinLogarithm nu z)

theorem poissonFinite_of_le_volume {nu : Measure ℝ} (hnu : nu ≤ volume) :
    IsPoissonFinite nu := by
  exact (isPoissonFinite_iff nu).mpr
    (((isPoissonFinite_iff volume).mp isPoissonFinite_volume).mono_measure hnu)

theorem isFiniteMeasure_kreinWeightedMeasure {nu : Measure ℝ} (hnu : IsPoissonFinite nu) :
    IsFiniteMeasure (kreinWeightedMeasure nu) :=
  isFiniteMeasure_withDensity ((isPoissonFinite_iff_lintegral_lt_top nu).mp hnu).ne

/-- Holomorphy follows from the genuine finite-measure resolvent transform
after the exact weighted-measure conversion. -/
theorem differentiableOn_kreinLogarithm {nu : Measure ℝ} (hnu : IsPoissonFinite nu) :
    DifferentiableOn ℂ (kreinLogarithm nu) UpperHalfPlane.upperHalfPlaneSet := by
  let rho := kreinWeightedMeasure nu
  have : IsFiniteMeasure rho := isFiniteMeasure_kreinWeightedMeasure hnu
  have hrep : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      kreinLogarithm nu z = rho.real univ*z+(1+z^2)*resolventTransform rho z := by
    intro z hz
    exact (nu.integral_subtractedResolventKernel_eq_integral_nevanlinnaKernel hz.ne').trans
      (rho.integral_nevanlinnaKernel_eq_add_mul_resolventTransform hz.ne')
  have hpoly : DifferentiableOn ℂ
      (fun z : ℂ => (rho.real univ : ℂ)*z+(1+z^2)*resolventTransform rho z)
      UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    have hres := (hasDerivAt_resolventTransform_of_im_ne_zero (μ := rho) hz.ne').differentiableAt
    exact (((differentiableAt_const _).mul differentiableAt_id).add
      (((differentiableAt_const _).add (differentiableAt_id.pow 2)).mul hres)).differentiableWithinAt
  exact hpoly.congr hrep

/-- The imaginary part of the phase integral lies in the closed strip of
height pi. The upper bound uses actual measure order `nu ≤ volume`. -/
theorem kreinLogarithm_im_mem_Icc {nu : Measure ℝ} (hnu : nu ≤ volume)
    {z : ℂ} (hz : 0<z.im) : (kreinLogarithm nu z).im ∈ Icc 0 Real.pi := by
  have hpf := poissonFinite_of_le_volume hnu
  have hkernel : Integrable (subtractedResolventKernel z) nu :=
    integrable_subtractedResolventKernel
      ((isPoissonFinite_iff_lintegral_lt_top nu).mp hpf) hz.ne'
  have him : (kreinLogarithm nu z).im =
      ∫ t, (subtractedResolventKernel z t).im ∂nu := (integral_im hkernel).symm
  have hintvol : Integrable (fun t => (subtractedResolventKernel z t).im) volume := by
    simp_rw [subtractedResolventKernel_im_eq_pi_mul_upperHalfPlanePoissonKernel]
    exact (isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel z).const_mul Real.pi
  have hpositive : ∀ t, 0 ≤ (subtractedResolventKernel z t).im := by
    intro t
    rw [subtractedResolventKernel_im_eq_pi_mul_upperHalfPlanePoissonKernel]
    exact mul_nonneg Real.pi_pos.le (upperHalfPlanePoissonKernel_nonneg hz.le t)
  rw [him]
  refine ⟨integral_nonneg hpositive, ?_⟩
  calc
    ∫ t, (subtractedResolventKernel z t).im ∂nu ≤
        ∫ t, (subtractedResolventKernel z t).im :=
      integral_mono_measure hnu (ae_of_all _ hpositive) hintvol
    _ = Real.pi := by
      simp_rw [subtractedResolventKernel_im_eq_pi_mul_upperHalfPlanePoissonKernel]
      rw [integral_const_mul, integral_upperHalfPlanePoissonKernel hz, mul_one]

theorem differentiableOn_kreinFunction {nu : Measure ℝ} (hnu : nu ≤ volume) :
    DifferentiableOn ℂ (kreinFunction nu) UpperHalfPlane.upperHalfPlaneSet :=
  (differentiableOn_kreinLogarithm (poissonFinite_of_le_volume hnu)).cexp

theorem kreinFunction_im_nonneg {nu : Measure ℝ} (hnu : nu ≤ volume)
    {z : ℂ} (hz : 0<z.im) : 0 ≤ (kreinFunction nu z).im := by
  obtain ⟨hlo,hhi⟩ := kreinLogarithm_im_mem_Icc hnu hz
  rw [kreinFunction, Complex.exp_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hlo hhi)

/-- A genuine uniquely represented positive measure is constructed from the
Krein exponential by the kernel-checked Herglotz theorem. No spectral or
Schrödinger realization property is assumed or concluded here. -/
theorem existsUnique_kreinFunction_representation {nu : Measure ℝ} (hnu : nu ≤ volume) :
    ∃! p : ℝ×ℝ×Measure ℝ,
      0≤p.2.1 ∧ (∫⁻ t, ENNReal.ofReal (1+t^2)⁻¹ ∂p.2.2)<⊤ ∧
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        kreinFunction nu z = p.1+p.2.1*z+∫ t, subtractedResolventKernel z t ∂p.2.2 :=
  existsUnique_eq_subtractedResolventKernel_add (differentiableOn_kreinFunction hnu)
    fun _ hz => kreinFunction_im_nonneg hnu hz

#print axioms poissonFinite_of_le_volume
#print axioms isFiniteMeasure_kreinWeightedMeasure
#print axioms differentiableOn_kreinLogarithm
#print axioms kreinLogarithm_im_mem_Icc
#print axioms differentiableOn_kreinFunction
#print axioms kreinFunction_im_nonneg
#print axioms existsUnique_kreinFunction_representation

end Cantor.InverseSpectral.Realization
