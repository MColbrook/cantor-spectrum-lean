module

public import Cantor.ThinSpectrum.ClassicalGraph
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Quantitative genuine L² bounds for cutoff functions

The squared norm is identified with the actual Lebesgue integral of the
squared pointwise norm. Upper bounds use the actual measure of a support
interval, and lower bounds use an actual interval on which the cutoff is one.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set MeasureTheory Cantor.Operators Filter
open scoped InnerProductSpace

theorem l2_norm_sq_eq_integral_norm_sq (fL : L2Space ℝ) :
    ‖fL‖^2=∫ x : ℝ, ‖fL x‖^2 := by
  calc
    ‖fL‖^2 = Complex.re ⟪fL,fL⟫_ℂ := by
      simpa using! (norm_sq_eq_re_inner (𝕜 := ℂ) fL)
    _ = ∫ x : ℝ, ‖fL x‖^2 := by
      rw [L2.inner_def]
      have hinner : (fun x : ℝ => ⟪fL x,fL x⟫_ℂ)=
          (fun x : ℝ => ((‖fL x‖^2 : ℝ):ℂ)) := by
        funext x
        simpa only [Complex.ofReal_pow] using!
          (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (fL x))
      rw [hinner,integral_complex_ofReal,Complex.ofReal_re]

theorem l2_norm_sq_eq_integral_of_ae (fL : L2Space ℝ) {f : ℝ → ℂ}
    (hfae : fL =ᵐ[volume] f) : ‖fL‖^2=∫ x : ℝ, ‖f x‖^2 := by
  rw [l2_norm_sq_eq_integral_norm_sq]
  apply integral_congr_ae
  filter_upwards [hfae] with x hx
  rw [hx]

theorem l2_norm_sq_le_interval_bound (fL : L2Space ℝ) {f : ℝ → ℂ}
    (hfae : fL =ᵐ[volume] f) {a b B : ℝ} (hab : a ≤ b)
    (hsupport : ∀ x ∉ Icc a b, f x=0) (hbound : ∀ x, ‖f x‖ ≤ B) :
    ‖fL‖^2 ≤ (b-a)*B^2 := by
  have hfmem : MemLp f 2 volume := (Lp.memLp fL).ae_eq hfae
  have hfi : Integrable (fun x => ‖f x‖^2) volume := hfmem.norm.integrable_sq
  have hBi : Integrable ((Icc a b).indicator (fun _ : ℝ => B^2)) volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact continuousOn_const.integrableOn_compact isCompact_Icc
  rw [l2_norm_sq_eq_integral_of_ae fL hfae]
  calc
    (∫ x : ℝ, ‖f x‖^2) ≤ ∫ x : ℝ, (Icc a b).indicator (fun _ => B^2) x := by
      apply integral_mono_ae hfi hBi
      filter_upwards [] with x
      by_cases hx : x ∈ Icc a b
      · rw [indicator_of_mem hx]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2
      · simp only [indicator_of_notMem hx,hsupport x hx,norm_zero,zero_pow (by decide : (2:ℕ)≠0),le_refl]
    _ = (b-a)*B^2 := by
      rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul]
      simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Integrating any subinterval gives a lower bound on the actual squared
L² norm; this will be applied on an interval where a cutoff equals one. -/
theorem interval_integral_norm_sq_le_l2_norm_sq (fL : L2Space ℝ) {f : ℝ → ℂ}
    (hfae : fL =ᵐ[volume] f) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, ‖f x‖^2) ≤ ‖fL‖^2 := by
  have hfmem : MemLp f 2 volume := (Lp.memLp fL).ae_eq hfae
  have hfi : Integrable (fun x => ‖f x‖^2) volume := hfmem.norm.integrable_sq
  rw [l2_norm_sq_eq_integral_of_ae fL hfae,intervalIntegral.integral_of_le hab]
  exact setIntegral_le_integral hfi (Eventually.of_forall fun _ => sq_nonneg _)

#print axioms l2_norm_sq_eq_integral_norm_sq
#print axioms l2_norm_sq_le_interval_bound
#print axioms interval_integral_norm_sq_le_l2_norm_sq

end Cantor.ThinSpectrum
