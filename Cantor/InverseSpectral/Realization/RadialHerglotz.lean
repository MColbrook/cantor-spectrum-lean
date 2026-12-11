module

public import TauCeti.Analysis.Complex.Herglotz.WeakConvergence
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Actual radial Herglotz measures

The measures below are the positive radial boundary densities, rather than
arbitrary representing measures chosen separately at each radius. The explicit
representation proof adapts the private radial lemma in the canonical Tau Ceti
`Analysis.Complex.Herglotz.Basic` (Apache-2.0); weak convergence reuses its
`tendsto_finiteMeasure_of_re_herglotzTransform_tendsto`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace Cantor.InverseSpectral.Realization

open Complex MeasureTheory Metric Set Filter TauCeti
open scoped Real Topology

/-- Positive normalized arc density of the actual function at radius `r`. -/
def radialHerglotzMeasure (F : ℂ → ℂ) (r : ℝ) : Measure Circle :=
  circleDensityMeasure (fun z => (F ((r : ℂ)*z)).re)

theorem radialHerglotz_circleIntegrable {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    CircleIntegrable (fun z => (F ((r : ℂ)*z)).re) 0 1 := by
  have hmaps : MapsTo (fun z : ℂ => (r : ℂ)*z) (closedBall 0 1) (ball 0 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0]
    nlinarith [norm_nonneg z]
  have hdiff : DifferentiableOn ℂ (fun z => F ((r : ℂ)*z)) (closedBall 0 1) :=
    hF.comp (by fun_prop) hmaps
  exact (continuous_re.comp_continuousOn
    (hdiff.continuousOn.mono sphere_subset_closedBall)).circleIntegrable zero_le_one

theorem isFiniteMeasure_radialHerglotzMeasure {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    IsFiniteMeasure (radialHerglotzMeasure F r) :=
  isFiniteMeasure_circleDensityMeasure (radialHerglotz_circleIntegrable hF hr0 hr1)

/-- Exact Herglotz identity for the explicit radial density. -/
theorem radialHerglotzMeasure_transform {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1))
    (hre : ∀ w∈ball (0 : ℂ) 1, 0≤(F w).re)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) {w : ℂ} (hw : w∈ball (0 : ℂ) 1) :
    F ((r : ℂ)*w) = (radialHerglotzMeasure F r).herglotzTransform w + (F 0).im*I := by
  have hmaps : MapsTo (fun z : ℂ => (r : ℂ)*z) (closedBall 0 1) (ball 0 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0]
    nlinarith [norm_nonneg z]
  have hdiff : DifferentiableOn ℂ (fun z => F ((r : ℂ)*z)) (closedBall 0 1) :=
    hF.comp (by fun_prop) hmaps
  have hφi := radialHerglotz_circleIntegrable hF hr0 hr1
  have hφ0 : ∀ z∈sphere (0 : ℂ) 1, 0≤(F ((r : ℂ)*z)).re :=
    fun z hz => hre _ (hmaps (sphere_subset_closedBall hz))
  have hcl : DiffContOnCl ℂ (fun z => F ((r : ℂ)*z)) (ball 0 1) :=
    DifferentiableOn.diffContOnCl (by rwa [closure_ball 0 one_ne_zero])
  have h := hcl.circleAverage_herglotzRieszKernel_smul_re_add hw
  rw [mul_zero] at h
  rw [radialHerglotzMeasure, Measure.herglotzTransform_def, ← h,
    integral_circleDensityMeasure hφi.1.aestronglyMeasurable hφ0
      (fun z => (z+w)/(z-w))]
  congr 2
  ext z
  simp [herglotzRieszKernel_def, Complex.real_smul, mul_comm]

/-- The standard radial approximation, including the harmless radius zero. -/
def radialRadius (n : ℕ) : ℝ := 1-1/((n : ℝ)+1)

theorem radialRadius_nonneg (n : ℕ) : 0≤radialRadius n := by
  have hn : (0 : ℝ)≤n := Nat.cast_nonneg n
  dsimp [radialRadius]
  have : 1/((n : ℝ)+1)≤1 := (div_le_one (by positivity)).mpr (by linarith)
  linarith

theorem radialRadius_lt_one (n : ℕ) : radialRadius n<1 := by
  dsimp [radialRadius]
  have : 0<1/((n : ℝ)+1) := by positivity
  linarith

theorem tendsto_radialRadius : Tendsto radialRadius atTop (𝓝 1) := by
  have heq : radialRadius = fun n : ℕ => 1-((n : ℝ)+1)⁻¹ := by
    funext n
    dsimp [radialRadius]
    rw [one_div]
  rw [heq]
  simpa only [sub_zero, one_div] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat

def radialFiniteHerglotzMeasure (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (ball 0 1)) (n : ℕ) : FiniteMeasure Circle :=
  ⟨radialHerglotzMeasure F (radialRadius n),
    isFiniteMeasure_radialHerglotzMeasure hF (radialRadius_nonneg n) (radialRadius_lt_one n)⟩

/-- Actual weak convergence to any representing measure of the same analytic
function. Uniqueness is supplied by the canonical Herglotz theorem. -/
theorem tendsto_radialHerglotzMeasure {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1))
    (hre : ∀ w∈ball (0 : ℂ) 1, 0≤(F w).re)
    {mu : FiniteMeasure Circle}
    (hrep : ∀ w∈ball (0 : ℂ) 1, F w = (mu : Measure Circle).herglotzTransform w + (F 0).im*I) :
    Tendsto (radialFiniteHerglotzMeasure F hF) atTop (𝓝 mu) := by
  apply tendsto_finiteMeasure_of_re_herglotzTransform_tendsto
  intro w hw
  have hrad : Tendsto (fun n => (radialRadius n : ℂ)*w) atTop (𝓝 w) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_radialRadius).mul_const w
  have hlim := ((hF.continuousOn.continuousAt (isOpen_ball.mem_nhds hw)).tendsto.comp hrad).re
  have heq (n : ℕ) : ((radialHerglotzMeasure F (radialRadius n)).herglotzTransform w).re =
      (F ((radialRadius n : ℂ)*w)).re := by
    have h := congrArg Complex.re (radialHerglotzMeasure_transform hF hre
      (radialRadius_nonneg n) (radialRadius_lt_one n) hw)
    simpa using h.symm
  have heq0 : ((mu : Measure Circle).herglotzTransform w).re = (F w).re := by
    have h := congrArg Complex.re (hrep w hw)
    simpa using h.symm
  change Tendsto (fun n => ((radialHerglotzMeasure F (radialRadius n)).herglotzTransform w).re)
    atTop (𝓝 ((mu : Measure Circle).herglotzTransform w).re)
  simp_rw [heq, heq0]
  simpa only [Function.comp_def, RCLike.re_eq_complex_re] using hlim

#print axioms radialHerglotz_circleIntegrable
#print axioms isFiniteMeasure_radialHerglotzMeasure
#print axioms radialHerglotzMeasure_transform
#print axioms radialRadius_nonneg
#print axioms radialRadius_lt_one
#print axioms tendsto_radialRadius
#print axioms tendsto_radialHerglotzMeasure

end Cantor.InverseSpectral.Realization
