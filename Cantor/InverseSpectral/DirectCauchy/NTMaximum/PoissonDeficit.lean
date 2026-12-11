module

public import Cantor.InverseSpectral.HomogeneousPW.PoissonLower
public import Cantor.InverseSpectral.DirectCauchy.AEMaximum.OriginalMaximum
public import Cantor.InverseSpectral.DirectCauchy.SubharmonicMean
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Actual carrier Poisson mass at points above a nearby carrier interval

The explicit lower bound is uniform when the height is at least r/4
and the distance to the carrier centre is at most 3r. It will be used
on a genuine positive-area cap in a carrier-free ball.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter Metric Set TauCeti InnerProductSpace MeasureTheory
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem poisson_kernel_lower_of_near_carrier {x r t : ℝ} {z : ℂ}
    (hr : 0<r) (hzheight : r/4≤z.im) (hznear : ‖z-(x:ℂ)‖≤3*r)
    (ht : t∈ball x r) :
    1/(64*Real.pi*r)≤upperHalfPlanePoissonKernel z t := by
  have hzpos : 0<z.im := by linarith
  have htd : dist (t:ℂ) (x:ℂ)<r := by
    simpa only [mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using! ht
  have hzd : dist (x:ℂ) z≤3*r := by simpa only [dist_eq_norm,norm_sub_rev] using hznear
  have hn : ‖(t:ℂ)-z‖≤4*r := by
    have hh := dist_triangle (t:ℂ) (x:ℂ) z
    rw [dist_eq_norm] at hh
    linarith
  have hsq : normSq ((t:ℂ)-z)≤16*r^2 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [sq_le_sq₀ (norm_nonneg ((t:ℂ)-z)) (by positivity : 0≤4*r) |>.mpr hn]
  have hne : (t:ℂ)-z≠0 := by
    intro he
    have hh := congrArg Complex.im he
    simp only [sub_im,ofReal_im,zero_im] at hh
    linarith
  have hd : 0<Real.pi*normSq ((t:ℂ)-z) := mul_pos Real.pi_pos (Complex.normSq_pos.mpr hne)
  rw [upperHalfPlanePoissonKernel_eq]
  apply (div_le_div_iff₀ (by positivity : 0<64*Real.pi*r) hd).mpr
  simp only [one_mul]
  calc
    Real.pi*normSq ((t:ℂ)-z)≤Real.pi*(16*r^2) := mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
    _=(r/4)*(64*Real.pi*r) := by ring
    _≤z.im*(64*Real.pi*r) := mul_le_mul_of_nonneg_right hzheight (by positivity)

theorem carrier_poisson_mass_lower_of_near_carrier {K : Set ℝ} (hK : MeasurableSet K)
    {x r kappa : ℝ} {z : ℂ} (hr : 0<r) (hk : 0≤kappa)
    (hmass : kappa*r≤volume.real (K∩ball x r))
    (hzheight : r/4≤z.im) (hznear : ‖z-(x:ℂ)‖≤3*r) :
    kappa/(64*Real.pi)≤∫t in K,upperHalfPlanePoissonKernel z t := by
  let A : Set ℝ := K∩ball x r
  have hA : MeasurableSet A := hK.inter measurableSet_ball
  have hfin : volume A≠∞ := measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
  have hki : Integrable (upperHalfPlanePoissonKernel z) :=
    isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel z
  have hbound := setIntegral_ge_of_const_le_real hA hfin
    (fun t ht => poisson_kernel_lower_of_near_carrier hr hzheight hznear ht.2) hki.restrict
  have hzpos : 0≤z.im := by linarith
  calc
    kappa/(64*Real.pi)=(kappa*r)/(64*Real.pi*r) := by field_simp
    _≤volume.real A/(64*Real.pi*r) := div_le_div_of_nonneg_right hmass (by positivity)
    _≤∫t in A,upperHalfPlanePoissonKernel z t := by
      simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using hbound
    _≤∫t in K,upperHalfPlanePoissonKernel z t :=
      setIntegral_mono_set hki.restrict
        (Eventually.of_forall (upperHalfPlanePoissonKernel_nonneg hzpos)) inter_subset_left.eventuallySubset

#print axioms poisson_kernel_lower_of_near_carrier
#print axioms carrier_poisson_mass_lower_of_near_carrier

end Cantor.InverseSpectral.DirectCauchy
