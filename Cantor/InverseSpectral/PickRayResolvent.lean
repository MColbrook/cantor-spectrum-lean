module

public import Cantor.InverseSpectral.FinitePickDerivative
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The finite-measure derivative mass on the genuine Pick asymptotic ray

Dominated convergence is applied to the actual resolvent integrand. This
does not identify a measure's mass by an unproved numerical asymptotic.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral

open Bornology Complex Filter Set TauCeti MeasureTheory
open scoped Topology

theorem pickAsymptoticRay_im_pos (n : ℕ) : 0<(pickAsymptoticRay n).im := by
  rw [pickAsymptoticRay_im]
  positivity

theorem norm_pickAsymptoticRay_le (n : ℕ) : ‖pickAsymptoticRay n‖≤2*((n:ℝ)+1) := by
  calc
    _ ≤ |(pickAsymptoticRay n).re|+|(pickAsymptoticRay n).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = _ := by rw [pickAsymptoticRay_re,pickAsymptoticRay_im];simp [abs_of_pos (by positivity : 0<(n:ℝ)+1)];ring

theorem norm_pickRay_mul_resolvent_le (n : ℕ) (x : ℝ) :
    ‖pickAsymptoticRay n*resolvent (pickAsymptoticRay n) x‖≤2 := by
  rw [norm_mul]
  calc
    _ ≤ (2*((n:ℝ)+1))*|(pickAsymptoticRay n).im|⁻¹ :=
      mul_le_mul (norm_pickAsymptoticRay_le n)
        (Complex.norm_resolvent_real_le _ _ (pickAsymptoticRay_im_pos n).ne')
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [pickAsymptoticRay_im,abs_of_pos (by positivity : 0<(n:ℝ)+1)];field_simp

theorem tendsto_pickRay_mul_resolvent (x : ℝ) :
    Tendsto (fun n => pickAsymptoticRay n*resolvent (pickAsymptoticRay n) x)
      atTop (𝓝 (-1:ℂ)) := by
  have hi := tendsto_inv₀_cobounded.comp tendsto_pickAsymptoticRay_cobounded
  have hbase : Tendsto (fun n => (x:ℂ)*(pickAsymptoticRay n)⁻¹-1) atTop (𝓝 (-1:ℂ)) := by
    simpa using (tendsto_const_nhds.mul hi).sub tendsto_const_nhds
  have hlim := hbase.inv₀ (by norm_num : (-1:ℂ)≠0)
  have htarget : Tendsto (fun n => ((x:ℂ)*(pickAsymptoticRay n)⁻¹-1)⁻¹) atTop (𝓝 (-1:ℂ)) := by
    simpa using hlim
  apply htarget.congr
  intro n
  have hw : pickAsymptoticRay n≠0 := by
    intro heq
    have := pickAsymptoticRay_im_pos n
    simp [heq] at this
  have hden : (x:ℂ)-pickAsymptoticRay n≠0 := by
    intro heq
    have hi0 := congrArg Complex.im heq
    simp only [Complex.sub_im,Complex.ofReal_im,Complex.zero_im,zero_sub,neg_eq_zero] at hi0
    exact (pickAsymptoticRay_im_pos n).ne' hi0
  rw [Complex.resolvent_real_eq_inv]
  field_simp [hw,hden]

theorem tendsto_sq_pickRay_mul_deriv_resolventTransform (mu : Measure ℝ) [IsFiniteMeasure mu] :
    Tendsto (fun n => (pickAsymptoticRay n)^2*deriv (resolventTransform mu) (pickAsymptoticRay n))
      atTop (𝓝 (mu.real univ:ℂ)) := by
  have hdom := tendsto_integral_of_dominated_convergence (μ:=mu) (fun _ : ℝ => (4:ℝ))
    (F:=fun n x => (pickAsymptoticRay n*resolvent (pickAsymptoticRay n) x)^2)
    (f:=fun _ => (1:ℂ))
    (fun n => ((continuous_const.mul (Complex.continuous_resolvent_real (pickAsymptoticRay_im_pos n).ne')).pow 2).aestronglyMeasurable)
    (integrable_const _) (fun n => Filter.Eventually.of_forall (fun x => by
      rw [norm_pow]
      nlinarith [norm_pickRay_mul_resolvent_le n x,norm_nonneg (pickAsymptoticRay n*resolvent (pickAsymptoticRay n) x)]))
    (Filter.Eventually.of_forall (fun x => by simpa using (tendsto_pickRay_mul_resolvent x).pow 2))
  have htarget : Tendsto (fun n => ∫x : ℝ,
      (pickAsymptoticRay n*resolvent (pickAsymptoticRay n) x)^2 ∂mu)
      atTop (𝓝 (mu.real univ:ℂ)) := by simpa using hdom
  apply htarget.congr
  intro n
  rw [(hasDerivAt_resolventTransform_of_im_ne_zero (μ:=mu) (pickAsymptoticRay_im_pos n).ne').deriv,
    ←integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by ring)

#print axioms pickAsymptoticRay_im_pos
#print axioms norm_pickAsymptoticRay_le
#print axioms norm_pickRay_mul_resolvent_le
#print axioms tendsto_pickRay_mul_resolvent
#print axioms tendsto_sq_pickRay_mul_deriv_resolventTransform

end Cantor.InverseSpectral
