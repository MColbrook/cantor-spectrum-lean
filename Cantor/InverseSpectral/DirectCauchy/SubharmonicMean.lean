module

public import Cantor.InverseSpectral.DirectCauchy.DenjoySubharmonic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.MeasureTheory.Group.Integral
public import TauCeti.MeasureTheory.Measure.OpenPos

/-! # Full-radius mean inequalities for actual continuous subharmonic functions

The harmonic Dirichlet solution on a ball and the proved comparison
principle give the sphere inequality. Polar integration gives the ball
inequality. This extends the canonical smooth nonnegative-Laplacian
proof to the actual local-submean class; it does not apply the submean
property to small powers of a harmonic function.

Reuse: Tau Ceti contributors, Apache-2.0, Harmonic/MeanValue/Basic.lean
and PDE/PoissonIntegral/Ball.lean, at the pinned canonical revision.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open InnerProductSpace MeasureTheory Metric Set Filter TauCeti
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {mu : Measure E} [mu.IsAddHaarMeasure] {u : E → ℝ} {c : E} {R : ℝ}

theorem subharmonic_mul_le_sphere_integral
    (hu : SubharmonicOn u (ball c R)) (huc : ContinuousOn u (closedBall c R))
    (hR : 0 ≤ R) :
    mu.toSphere.real univ * u c ≤
      ∫theta : sphere (0 : E) 1, u (c + R • (theta : E)) ∂mu.toSphere := by
  by_cases hRp : 0 < R
  · obtain ⟨H, hH, hHc, hHb⟩ :=
      exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
        (huc.mono sphere_subset_closedBall)
    have hcomp := hu.le_of_le_sphere huc hH hHc (fun x hx => (hHb hx).ge)
    have hcenter := hcomp c (mem_closedBall_self hR)
    have heq : (∫theta : sphere (0 : E) 1, u (c + R • (theta : E)) ∂mu.toSphere) =
        ∫theta : sphere (0 : E) 1, H (c + R • (theta : E)) ∂mu.toSphere := by
      apply integral_congr_ae
      apply ae_of_all
      intro theta
      have hm : c + R • (theta : E) ∈ sphere c R := by
        simp only [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hR, norm_eq_of_mem_sphere theta, mul_one]
      exact (hHb hm).symm
    rw [heq, hH.integral_toSphere_eq_of_continuousOn hHc hRp, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hcenter measureReal_nonneg
  · have hzero : R = 0 := le_antisymm (le_of_not_gt hRp) hR
    simp only [hzero, zero_smul, add_zero, integral_const, smul_eq_mul, le_refl]

theorem subharmonic_mul_le_ball_integral_zero
    (hu : SubharmonicOn u (ball (0 : E) R))
    (huc : ContinuousOn u (closedBall (0 : E) R)) :
    mu.real (ball (0 : E) R) * u 0 ≤ ∫x in ball (0 : E) R, u x ∂mu := by
  have hcont : ContinuousOn (fun s : ℝ => s ^ (Module.finrank ℝ E - 1) *
      ∫theta : sphere (0 : E) 1, u (s • (theta : E)) ∂mu.toSphere) (Icc 0 R) :=
    (continuousOn_pow _).mul huc.integral_toSphere_smul
  rw [setIntegral_ball_zero_eq_integral_Ioo ((huc.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall),
    ←integral_Ioo_pow_mul_toSphere_real_univ, mul_assoc, ←integral_mul_const]
  have hpow : IntegrableOn (fun s : ℝ => s ^ (Module.finrank ℝ E - 1)) (Ioo 0 R) :=
    (continuous_pow _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine setIntegral_mono_on (hpow.mul_const _)
    ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
    measurableSet_Ioo (fun s hs => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs.1.le _))
  simpa only [zero_add] using subharmonic_mul_le_sphere_integral
    (hu.mono (ball_subset_ball hs.2.le))
    (huc.mono (closedBall_subset_closedBall hs.2.le)) hs.1.le

theorem subharmonic_mul_le_ball_integral
    (hu : SubharmonicOn u (ball c R)) (huc : ContinuousOn u (closedBall c R)) :
    mu.real (ball c R) * u c ≤ ∫x in ball c R, u x ∂mu := by
  have hvc : ContinuousOn (fun y : E => u (y + c)) (closedBall 0 R) :=
    huc.comp (continuousOn_id.add continuousOn_const) (fun y hy => by
      simpa only [mem_closedBall, dist_eq_norm, sub_zero, add_sub_cancel_right] using hy)
  have hcont : ContinuousOn (fun s : ℝ => s ^ (Module.finrank ℝ E - 1) *
      ∫theta : sphere (0 : E) 1, u (s • (theta : E) + c) ∂mu.toSphere) (Icc 0 R) :=
    (continuousOn_pow _).mul hvc.integral_toSphere_smul
  rw [Measure.addHaar_real_ball_center, setIntegral_ball_eq_setIntegral_ball_zero_add,
    setIntegral_ball_zero_eq_integral_Ioo ((hvc.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall),
    ←integral_Ioo_pow_mul_toSphere_real_univ, mul_assoc, ←integral_mul_const]
  have hpow : IntegrableOn (fun s : ℝ => s ^ (Module.finrank ℝ E - 1)) (Ioo 0 R) :=
    (continuous_pow _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine setIntegral_mono_on (hpow.mul_const _)
    ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
    measurableSet_Ioo (fun s hs => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs.1.le _))
  simpa only [add_comm] using subharmonic_mul_le_sphere_integral
    (hu.mono (ball_subset_ball hs.2.le))
    (huc.mono (closedBall_subset_closedBall hs.2.le)) hs.1.le

theorem subharmonic_le_ball_average
    (hu : SubharmonicOn u (ball c R)) (huc : ContinuousOn u (closedBall c R))
    (hR : 0 < R) : u c ≤ ⨍x in ball c R, u x ∂mu := by
  have hpos : 0 < mu.real (ball c R) := measureReal_ball_pos mu c hR
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos]
  exact subharmonic_mul_le_ball_integral hu huc

#print axioms subharmonic_mul_le_sphere_integral
#print axioms subharmonic_mul_le_ball_integral_zero
#print axioms subharmonic_mul_le_ball_integral
#print axioms subharmonic_le_ball_average

end Cantor.InverseSpectral.DirectCauchy
