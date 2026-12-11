module

public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.FiniteMeasureTrace
public import Cantor.InverseSpectral.DirectCauchy.FiniteCauchyMoment.PoissonReproduction
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation

/-! # Actual positive translates of the finite Cauchy square-root majorant

The majorant is the literal principal-square-root expression. A strictly
positive vertical translate is harmonic and continuous on the closed
upper half-plane, nonnegative, and bounded there by the actual mass and
the translate height. The proved bounded harmonic Poisson formula then
gives its exact real integral representation.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Set TauCeti
open UpperHalfPlane (upperHalfPlaneSet)
open CauchyTransform
open scoped Topology ENNReal

def cauchyRootMajorant (nu : Measure ℝ) : ℂ→ℝ := pickRootMajorant (resolventTransform nu)

def cauchyRootTranslate (nu : Measure ℝ) (epsilon : ℝ) (z : ℂ) : ℝ :=
  cauchyRootMajorant nu (z+(epsilon:ℂ)*I)

theorem pickRootMajorant_le_two_sqrt_norm (F : ℂ→ℂ) (z : ℂ) :
    pickRootMajorant F z≤2*Real.sqrt ‖F z‖ := by
  have hn : ‖-I*F z‖=‖F z‖ := by simp
  have hr := Complex.re_le_norm (-I*F z)
  rw [pickRootMajorant,Complex.sqrt,Complex.cpow_inv_two_re]
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  rw [hn] at hr ⊢
  linarith

theorem cauchyRootMajorant_le_of_height (nu : Measure ℝ) [IsFiniteMeasure nu]
    {z : ℂ} {epsilon : ℝ} (he : 0<epsilon) (hz : epsilon≤z.im) :
    cauchyRootMajorant nu z≤2*Real.sqrt (nu.real univ/epsilon) := by
  have hzi : 0<z.im := he.trans_le hz
  have hc := norm_resolventTransform_le (μ:=nu) hzi.ne'
  rw [abs_of_pos hzi] at hc
  have hnorm : ‖resolventTransform nu z‖≤nu.real univ/epsilon := by
    calc
      _≤z.im⁻¹*nu.real univ := hc
      _≤epsilon⁻¹*nu.real univ :=
        mul_le_mul_of_nonneg_right (inv_anti₀ he hz) measureReal_nonneg
      _=nu.real univ/epsilon := by ring
  exact (pickRootMajorant_le_two_sqrt_norm _ _).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm) (by norm_num))

theorem actual_cauchy_root_translate_data (nu : Measure ℝ) [IsFiniteMeasure nu]
    (hnu : nu≠0) {epsilon : ℝ} (he : 0<epsilon) :
    ContinuousOn (cauchyRootTranslate nu epsilon) {z : ℂ|0≤z.im} ∧
      HarmonicOnNhd (cauchyRootTranslate nu epsilon) upperHalfPlaneSet ∧
      (∀z : ℂ,0≤z.im → 0≤cauchyRootTranslate nu epsilon z) ∧
      (∀z : ℂ,0≤z.im → cauchyRootTranslate nu epsilon z≤
        2*Real.sqrt (nu.real univ/epsilon)) ∧
      ∀z∈upperHalfPlaneSet,cauchyRootTranslate nu epsilon z=
        ∫t,upperHalfPlanePoissonKernel z t*cauchyRootTranslate nu epsilon (t:ℂ) := by
  have hU : HarmonicOnNhd (cauchyRootMajorant nu) upperHalfPlaneSet :=
    harmonicOnNhd_pickRootMajorant (differentiableOn_finite_measure_cauchy nu)
      (fun z hz => im_resolventTransform_pos hnu hz)
  have hshift (z : ℂ) (hz : 0≤z.im) : z+(epsilon:ℂ)*I∈upperHalfPlaneSet := by
    change 0<(z+(epsilon:ℂ)*I).im
    simpa only [add_im,mul_I_im,ofReal_re] using add_pos_of_nonneg_of_pos hz he
  have hc : ContinuousOn (cauchyRootTranslate nu epsilon) {z : ℂ|0≤z.im} := by
    intro z hz
    have hline : ContinuousAt (fun w : ℂ => w+(epsilon:ℂ)*I) z :=
      (continuous_id.add continuous_const).continuousAt
    have ht : ContinuousAt (fun w : ℂ => cauchyRootMajorant nu (w+(epsilon:ℂ)*I)) z :=
      (hU _ (hshift z hz)).1.continuousAt.tendsto.comp hline.tendsto
    exact ht.continuousWithinAt
  have hh : HarmonicOnNhd (cauchyRootTranslate nu epsilon) upperHalfPlaneSet := by
    intro z hz
    have hUs : HarmonicAt (cauchyRootMajorant nu) ((epsilon:ℂ)*I+(1:ℝ)•z) := by
      simpa only [one_smul,add_comm] using! hU _ (hshift z hz.le)
    have ht := (harmonicAt_comp_const_add_smul_iff ((epsilon:ℂ)*I) (one_ne_zero: (1:ℝ)≠0)).mpr hUs
    simpa only [one_smul,add_comm,cauchyRootTranslate] using! ht
  have h0 (z : ℂ) (hz : 0≤z.im) : 0≤cauchyRootTranslate nu epsilon z := by
    exact mul_nonneg (by norm_num) (Complex.sqrt_re_nonneg _)
  have hb (z : ℂ) (hz : 0≤z.im) : cauchyRootTranslate nu epsilon z≤
      2*Real.sqrt (nu.real univ/epsilon) := by
    apply cauchyRootMajorant_le_of_height nu he
    simpa only [add_im,mul_I_im,ofReal_re] using le_add_of_nonneg_left hz
  exact ⟨hc,hh,h0,hb,fun z hz => bounded_nonnegative_harmonic_eq_poisson hc hh h0 hb hz⟩

#print axioms pickRootMajorant_le_two_sqrt_norm
#print axioms cauchyRootMajorant_le_of_height
#print axioms actual_cauchy_root_translate_data

end Cantor.InverseSpectral.DirectCauchy
