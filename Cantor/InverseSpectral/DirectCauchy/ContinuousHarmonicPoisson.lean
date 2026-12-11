module

public import Cantor.InverseSpectral.Comb.PickBoundaryMaximum
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Bounded

/-! # Actual Poisson formula for a continuous bounded nonnegative harmonic function

Canonical positive-harmonic representation constructs its genuine
Poisson-finite measure. The proved continuous-boundary identification
recovers the literal real trace, and the actual uniform bound removes
the linear term. Thus a Dirichlet extension dominates its carrier Poisson
integral, with no supplied representation or boundary-density premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Set TauCeti UpperHalfPlane
open scoped Topology

theorem bounded_continuous_nonnegative_harmonic_poisson {H : ℂ→ℝ} {M : ℝ}
    (hHc : Continuous H) (hHh : HarmonicOnNhd H upperHalfPlaneSet)
    (hH0 : ∀z,0≤H z) (hHM : ∀z,H z≤M) {z : ℂ} (hz : 0<z.im) :
    H z=∫t : ℝ,upperHalfPlanePoissonKernel z t*H (t:ℂ) := by
  let v : ℂ→ℝ := fun w => H w+1
  let F : ℂ→ℂ := fun w => (v w:ℂ)*I
  have hvc : Continuous v := hHc.add continuous_const
  have hFc : Continuous F := (Complex.continuous_ofReal.comp hvc).mul continuous_const
  have hvh : HarmonicOnNhd v upperHalfPlaneSet := hHh.add (harmonicOnNhd_const 1)
  have hv0 (w : ℂ) : 0<v w := by dsimp only [v];linarith [hH0 w]
  have hvM (w : ℂ) : v w≤M+1 := by dsimp only [v];linarith [hHM w]
  obtain ⟨c,nu,hc,hnu,hrep⟩ :=
    exists_eq_mul_im_add_upperHalfPlanePoissonIntegral hvh (fun w _ => (hv0 w).le)
  have hlim0 : Tendsto (fun y : ℝ => v ((y:ℂ)*I)/y) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun y : ℝ => (M+1)/y) atTop (𝓝 0))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
      exact div_nonneg (hv0 _).le hy.le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
      exact div_le_div_of_nonneg_right (hvM _) hy.le
  have hc0 : c=0 := tendsto_nhds_unique
    (tendsto_div_of_eq_mul_im_add_upperHalfPlanePoissonIntegral hrep) hlim0
  have hFpos (w : ℂ) (_ : w∈upperHalfPlaneSet) : 0<(F w).im := by simpa [F] using! hv0 w
  have hFbound (t : ℝ) : (F (t:ℂ)).im≤M+1 := by simpa [F] using! hvM (t:ℂ)
  have hFrep (w : ℂ) (hw : w∈upperHalfPlaneSet) :
      (F w).im=c*w.im+upperHalfPlanePoissonIntegral nu w := by simpa [F] using! hrep w hw
  have hnuEq := Comb.poisson_measure_eq_continuous_boundary_density hFc.continuousOn hFpos hFbound hnu hFrep
  have hwm : Measurable (fun t : ℝ => v (t:ℂ)) := (hvc.comp Complex.continuous_ofReal).measurable
  have hk : Integrable (upperHalfPlanePoissonKernel z) :=
    isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel z
  have hHwm : AEStronglyMeasurable (fun t : ℝ => H (t:ℂ)) :=
    (hHc.comp Complex.continuous_ofReal).aestronglyMeasurable
  have hkH : Integrable (fun t : ℝ => upperHalfPlanePoissonKernel z t*H (t:ℂ)) :=
    hk.mul_bdd hHwm (Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hH0 _)];exact hHM _))
  have hid := hrep z hz
  rw [hc0,zero_mul,zero_add,hnuEq,upperHalfPlanePoissonIntegral_def] at hid
  simp only [F,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,
    Complex.I_re,mul_one,mul_zero,add_zero] at hid
  rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hwm.aemeasurable
    (Eventually.of_forall (fun t => (hv0 (t:ℂ)).le))] at hid
  simp only [smul_eq_mul] at hid
  have hint : (∫t : ℝ,v (t:ℂ)*upperHalfPlanePoissonKernel z t)=
      (∫t : ℝ,upperHalfPlanePoissonKernel z t*H (t:ℂ))+1 := by
    simp only [v,add_mul,one_mul]
    rw [integral_add (by simpa only [mul_comm] using! hkH) hk,
      integral_upperHalfPlanePoissonKernel hz]
    congr 1
    exact integral_congr_ae (Eventually.of_forall (fun t => mul_comm _ _))
  rw [hint] at hid
  dsimp only [v] at hid
  linarith

theorem carrier_poisson_integral_le_actual_harmonic {H : ℂ→ℝ} {M : ℝ}
    (hHc : Continuous H) (hHh : HarmonicOnNhd H upperHalfPlaneSet)
    (hH0 : ∀z,0≤H z) (hHM : ∀z,H z≤M) (K : Set ℝ) {z : ℂ} (hz : 0<z.im) :
    (∫t in K,upperHalfPlanePoissonKernel z t*H (t:ℂ))≤H z := by
  rw [bounded_continuous_nonnegative_harmonic_poisson hHc hHh hH0 hHM hz]
  have hk : Integrable (upperHalfPlanePoissonKernel z) :=
    isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel z
  have hi : Integrable (fun t : ℝ => upperHalfPlanePoissonKernel z t*H (t:ℂ)) :=
    hk.mul_bdd (hHc.comp Complex.continuous_ofReal).aestronglyMeasurable
      (Eventually.of_forall (fun t => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hH0 _)];exact hHM _))
  exact setIntegral_le_integral hi (Eventually.of_forall (fun t =>
    mul_nonneg (upperHalfPlanePoissonKernel_nonneg hz.le t) (hH0 _)))

#print axioms bounded_continuous_nonnegative_harmonic_poisson
#print axioms carrier_poisson_integral_le_actual_harmonic

end Cantor.InverseSpectral.DirectCauchy
