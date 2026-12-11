module

public import Cantor.InverseSpectral.PrimitiveBoundary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-! # Actual complex boundary limits from integrable-height derivative bounds

Two vertical paths and a horizontal path at their common positive height
give a Cauchy estimate in every small upper half-disc. The vertical power
is integrated exactly, with no supplied boundary value. Completeness then
constructs the full upper-half-plane limit, including tangential paths.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral

open Complex Filter MeasureTheory Metric Set TauCeti UpperHalfPlane
open scoped Topology

variable {F f : ℂ → ℂ}

theorem primitive_vertical_height_bound
    (hder : ∀ z ∈ upperHalfPlaneSet, HasDerivAt F (f z) z)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) {C alpha r : ℝ}
    (hC : 0 ≤ C) (halpha : 0 < alpha) (hr : z.im ≤ r)
    (hbd : ∀ t ∈ Icc z.im r,
      ‖f ((z.re:ℂ)+(t:ℂ)*I)‖ ≤ C*t^(alpha-1)) :
    ‖F ((z.re:ℂ)+(r:ℂ)*I)-F z‖ ≤ (C/alpha)*r^alpha := by
  have hr0 : 0 < r := lt_of_lt_of_le hz hr
  have hBi : IntervalIntegrable (fun t : ℝ => C*t^(alpha-1)) volume z.im r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr]
    exact continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht =>
      Or.inl (ne_of_gt (lt_of_lt_of_le (show 0 < z.im from hz) ht.1))))
  have hkey := norm_primitive_sub_le_integral hder hr
    (c:=(z.re:ℂ)) (v:=I)
    (fun t ht => by change 0 < ((z.re:ℂ)+(t:ℂ)*I).im; simpa using lt_of_lt_of_le hz ht.1)
    (fun t ht => by simpa only [Complex.norm_I, one_mul] using hbd t ht) hBi
  rw [Complex.re_add_im] at hkey
  apply hkey.trans
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < alpha-1))]
  have hexp : alpha-1+1=alpha := by ring
  rw [hexp]
  have hpow : 0 ≤ z.im^alpha := Real.rpow_nonneg hz.le _
  have hquot : 0 ≤ C/alpha := div_nonneg hC halpha.le
  calc
    _ = (C/alpha)*r^alpha-(C/alpha)*z.im^alpha := by ring
    _ ≤ _ := sub_le_self _ (mul_nonneg hquot hpow)

theorem primitive_horizontal_height_bound
    (hder : ∀ z ∈ upperHalfPlaneSet, HasDerivAt F (f z) z)
    {x c C alpha r : ℝ} (hr : 0 < r)
    (hbd : ∀ t ∈ Icc (0:ℝ) 1,
      ‖f ((c:ℂ)+(r:ℂ)*I+(t:ℂ)*((x-c:ℝ):ℂ))‖ ≤ C*r^(alpha-1)) :
    ‖F ((x:ℂ)+(r:ℂ)*I)-F ((c:ℂ)+(r:ℂ)*I)‖ ≤
      |x-c| * (C*r^(alpha-1)) := by
  have hkey := norm_primitive_sub_le_integral hder zero_le_one
    (c:=(c:ℂ)+(r:ℂ)*I) (v:=((x-c:ℝ):ℂ))
    (B:=fun _ => |x-c| * (C*r^(alpha-1)))
    (fun t ht => by change 0 < ((c:ℂ)+(r:ℂ)*I+(t:ℂ)*((x-c:ℝ):ℂ)).im; simpa using hr)
    (fun t ht => by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hbd t ht) (abs_nonneg _))
    intervalIntegrable_const
  have hzero : (c:ℂ)+(r:ℂ)*I+(0:ℂ)*((x-c:ℝ):ℂ) = (c:ℂ)+(r:ℂ)*I := by ring
  have hone : (c:ℂ)+(r:ℂ)*I+(1:ℂ)*((x-c:ℝ):ℂ) = (x:ℂ)+(r:ℂ)*I := by push_cast; ring
  simpa only [Complex.ofReal_one, Complex.ofReal_zero, hzero, hone,
    intervalIntegral.integral_const, sub_zero, one_smul] using hkey

theorem norm_primitive_sub_apex_le_height_power
    (hder : ∀ z ∈ upperHalfPlaneSet, HasDerivAt F (f z) z)
    {c C alpha R r : ℝ} (hC : 0 ≤ C) (halpha : 0 < alpha)
    (hr : 0 < r) (hrR : 2*r < R)
    (hbd : ∀ z ∈ ball (c:ℂ) R ∩ upperHalfPlaneSet,
      ‖f z‖ ≤ C*z.im^(alpha-1))
    {z : ℂ} (hz : z ∈ ball (c:ℂ) r ∩ upperHalfPlaneSet) :
    ‖F z-F ((c:ℂ)+(r:ℂ)*I)‖ ≤ C*(1/alpha+1)*r^alpha := by
  have hzn : ‖z-(c:ℂ)‖ < r := by simpa only [mem_ball,dist_eq_norm] using hz.1
  have hrereal : |z.re-c| ≤ ‖z-(c:ℂ)‖ := by
    simpa only [Complex.sub_re,Complex.ofReal_re] using Complex.abs_re_le_norm (z-(c:ℂ))
  have hre : |z.re-c| < r := hrereal.trans_lt hzn
  have him : 0 < z.im := hz.2
  have himr : z.im < r := by
    have h := (le_abs_self (z-(c:ℂ)).im).trans (Complex.abs_im_le_norm (z-(c:ℂ)))
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using h.trans_lt hzn
  have hbox (w : ℂ) (hwre : |w.re-c| < r) (hwim : w.im ≤ r) (hwpos : 0 < w.im) :
      w ∈ ball (c:ℂ) R ∩ upperHalfPlaneSet := by
    refine ⟨?_,hwpos⟩
    rw [mem_ball,dist_eq_norm]
    have hn := Complex.norm_le_abs_re_add_abs_im (w-(c:ℂ))
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
      sub_zero,abs_of_pos hwpos] at hn
    linarith
  have hv := primitive_vertical_height_bound hder hz.2 hC halpha himr.le (fun t ht => by
    have ht0 : 0 < t := him.trans_le ht.1
    have hp : (z.re:ℂ)+(t:ℂ)*I ∈ ball (c:ℂ) R ∩ upperHalfPlaneSet :=
      hbox _ (by simpa using hre) (by simpa using ht.2) (by simpa using ht0)
    simpa using hbd _ hp)
  have hh := primitive_horizontal_height_bound hder (x:=z.re) (c:=c) (alpha:=alpha) hr (fun t ht => by
    have hp : (c:ℂ)+(r:ℂ)*I+(t:ℂ)*((z.re-c:ℝ):ℂ) ∈ ball (c:ℂ) R ∩ upperHalfPlaneSet := by
      apply hbox
      · have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
        have hmul := mul_le_mul_of_nonneg_right ht1 (abs_nonneg (z.re-c))
        simpa [Complex.mul_re,abs_mul] using hmul.trans_lt (by simpa using hre)
      · simp
      · simpa using hr
    simpa using hbd _ hp)
  have hhr : |z.re-c| * (C*r^(alpha-1)) ≤ C*r^alpha := by
    calc
      _ ≤ r*(C*r^(alpha-1)) := mul_le_mul_of_nonneg_right hre.le (by positivity)
      _ = C*(r^(1:ℝ)*r^(alpha-1)) := by rw [Real.rpow_one]; ring
      _ = C*r^alpha := by rw [←Real.rpow_add hr]; congr 1; ring
  have hn : ‖F z-F ((c:ℂ)+(r:ℂ)*I)‖ ≤
      ‖F z-F ((z.re:ℂ)+(r:ℂ)*I)‖ +
      ‖F ((z.re:ℂ)+(r:ℂ)*I)-F ((c:ℂ)+(r:ℂ)*I)‖ := by
    simpa only [dist_eq_norm] using
      dist_triangle (F z) (F ((z.re:ℂ)+(r:ℂ)*I)) (F ((c:ℂ)+(r:ℂ)*I))
  have hv' : ‖F z-F ((z.re:ℂ)+(r:ℂ)*I)‖ ≤ (C/alpha)*r^alpha := by
    rw [norm_sub_rev]
    exact hv
  have hh' := hh.trans hhr
  calc
    _ ≤ _ := hn
    _ ≤ (C/alpha)*r^alpha+C*r^alpha := add_le_add hv' hh'
    _ = _ := by ring

theorem exists_tendsto_primitive_boundary_of_im_power_bound
    (hder : ∀ z ∈ upperHalfPlaneSet, HasDerivAt F (f z) z)
    {c C alpha R : ℝ} (hC : 0 < C) (halpha : 0 < alpha) (hR : 0 < R)
    (hbd : ∀ z ∈ ball (c:ℂ) R ∩ upperHalfPlaneSet,
      ‖f z‖ ≤ C*z.im^(alpha-1)) :
    ∃ v : ℂ, Tendsto F (𝓝[upperHalfPlaneSet] (c:ℂ)) (𝓝 v) := by
  apply exists_tendsto_of_forall_exists
  intro epsilon hepsilon
  have hK : 0 < 2*C*(1/alpha+1) := by positivity
  have hlim : Tendsto (fun r : ℝ => 2*C*(1/alpha+1)*r^alpha)
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => 2*C*(1/alpha+1)*r^alpha) :=
      continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr halpha.le))
    simpa only [Real.zero_rpow halpha.ne',mul_zero] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨r,hreps,hr,hrsmall⟩ :=
    ((hlim.eventually (gt_mem_nhds hepsilon)).and (Ioc_mem_nhdsGT (by linarith : 0<R/3))).exists
  refine ⟨r,hr,?_⟩
  intro z hz w hw
  have hrR : 2*r < R := by linarith
  have hzbd := norm_primitive_sub_apex_le_height_power hder hC.le halpha hr hrR hbd ⟨hz.2,hz.1⟩
  have hwbd := norm_primitive_sub_apex_le_height_power hder hC.le halpha hr hrR hbd ⟨hw.2,hw.1⟩
  rw [dist_eq_norm]
  have hn : ‖F z-F w‖ ≤ ‖F z-F ((c:ℂ)+(r:ℂ)*I)‖ +
      ‖F ((c:ℂ)+(r:ℂ)*I)-F w‖ := by
    simpa only [dist_eq_norm] using dist_triangle (F z) (F ((c:ℂ)+(r:ℂ)*I)) (F w)
  have hwbd' : ‖F ((c:ℂ)+(r:ℂ)*I)-F w‖ ≤ C*(1/alpha+1)*r^alpha := by
    rw [norm_sub_rev]
    exact hwbd
  linarith

#print axioms primitive_vertical_height_bound
#print axioms primitive_horizontal_height_bound
#print axioms norm_primitive_sub_apex_le_height_power
#print axioms exists_tendsto_primitive_boundary_of_im_power_bound

end Cantor.InverseSpectral
