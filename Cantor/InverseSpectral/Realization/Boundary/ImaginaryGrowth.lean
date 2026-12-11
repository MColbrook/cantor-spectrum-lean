module

public import Cantor.InverseSpectral.Realization.Boundary.ClosedSpectralRoot
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Actual imaginary-energy growth and zero linear coefficient

The explicit spectral root at iy has both coordinates sqrt(y/2). The
constructed Pick-lift physical budget controls the actual spectral map
there. It follows that its real part grows to infinity but divided by y
tends to zero. No asymptotic or linear-coefficient assumption is supplied.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane Metric
open scoped Topology

theorem spectralPrincipalRoot_imaginary {y : ℝ} (hy : 0<y) :
    spectralPrincipalRoot ((y:ℂ)*I)=(Real.sqrt (y/2):ℂ)+(Real.sqrt (y/2):ℂ)*I := by
  rw [←closedUpperSpectralRoot_eq_spectralPrincipalRoot
    (z:=(y:ℂ)*I) (by simpa using hy.le)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') I_ne_zero)]
  simp [closedUpperSpectralRoot,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]

variable {A F : ℂ→ℂ} (hpull : EqOn A (F ∘ spectralPrincipalRoot) upperHalfPlaneSet)
  {G : ℝ} (hbound : ∀w∈upperHalfPlaneSet,‖F w-w‖≤G/(2*w.im))

include hpull hbound

theorem norm_imaginary_spectral_error {y : ℝ} (hy : 0<y) :
    ‖A ((y:ℂ)*I)-((Real.sqrt (y/2):ℂ)+(Real.sqrt (y/2):ℂ)*I)‖≤G/(2*Real.sqrt (y/2)) := by
  have hyH : (y:ℂ)*I∈upperHalfPlaneSet := by simpa using hy
  have hs : 0<Real.sqrt (y/2) := Real.sqrt_pos.mpr (half_pos hy)
  rw [hpull hyH,Function.comp_apply,spectralPrincipalRoot_imaginary hy]
  simpa using hbound ((Real.sqrt (y/2):ℂ)+(Real.sqrt (y/2):ℂ)*I) (by simpa using hs)

theorem abs_re_imaginary_spectral_sub_sqrt_le {y : ℝ} (hy : 2≤y) :
    |(A ((y:ℂ)*I)).re-Real.sqrt (y/2)|≤|G| := by
  have hy0 : 0<y := lt_of_lt_of_le (by norm_num) hy
  have hs : 1≤Real.sqrt (y/2) := by
    have h := Real.sqrt_le_sqrt (show (1:ℝ)≤y/2 by linarith)
    simpa using h
  have hcoef : G/(2*Real.sqrt (y/2))≤|G| := by
    apply (div_le_iff₀ (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one hs))).mpr
    nlinarith [le_abs_self G,abs_nonneg G]
  have h := (Complex.abs_re_le_norm
    (A ((y:ℂ)*I)-((Real.sqrt (y/2):ℂ)+(Real.sqrt (y/2):ℂ)*I))).trans
      (norm_imaginary_spectral_error hpull hbound hy0)
  have hreal : |(A ((y:ℂ)*I)).re-Real.sqrt (y/2)|≤G/(2*Real.sqrt (y/2)) := by
    simpa using! h
  exact hreal.trans hcoef

theorem tendsto_re_imaginary_spectral_atTop :
    Tendsto (fun y : ℝ => (A ((y:ℂ)*I)).re) atTop atTop := by
  have hdiv : Tendsto (fun y : ℝ => y/2) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2*b)] with y hy
    linarith
  have hsqrt := Real.tendsto_sqrt_atTop.comp hdiv
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (2:ℝ),hsqrt.eventually_ge_atTop (b+|G|)] with y hy hsy
  dsimp only [Function.comp_def] at hsy
  have h := abs_re_imaginary_spectral_sub_sqrt_le hpull hbound hy
  linarith [(abs_le.mp h).1]

theorem tendsto_re_imaginary_spectral_div_id_zero :
    Tendsto (fun y : ℝ => (A ((y:ℂ)*I)).re/y) atTop (𝓝 0) := by
  have hsqrtInv : Tendsto (fun y : ℝ => 1/Real.sqrt y) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using! tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hconstDiv : Tendsto (fun y : ℝ => |G|/y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hupper : Tendsto (fun y : ℝ => (Real.sqrt y+|G|)/y) atTop (𝓝 0) := by
    have hadd : Tendsto (fun y : ℝ => 1/Real.sqrt y+|G|/y) atTop (𝓝 0) := by
      simpa only [add_zero] using! hsqrtInv.add hconstDiv
    apply hadd.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    have hs : Real.sqrt y≠0 := (Real.sqrt_pos.mpr hy).ne'
    have hsq : Real.sqrt y^2=y := Real.sq_sqrt hy.le
    field_simp
    nlinarith [hsq]
  rw [Metric.tendsto_nhds]
  intro epsilon hepsilon
  have hev : ∀ᶠy : ℝ in atTop,(Real.sqrt y+|G|)/y<epsilon :=
    hupper.eventually (gt_mem_nhds hepsilon)
  filter_upwards [eventually_ge_atTop (2:ℝ),hev] with y hy hsmall
  have hy0 : 0<y := lt_of_lt_of_le (by norm_num) hy
  have h := abs_le.mp (abs_re_imaginary_spectral_sub_sqrt_le hpull hbound hy)
  have ha : |(A ((y:ℂ)*I)).re|≤Real.sqrt (y/2)+|G| := by
    rw [abs_le]
    constructor <;> linarith [Real.sqrt_nonneg (y/2)]
  have hroot : Real.sqrt (y/2)≤Real.sqrt y := Real.sqrt_le_sqrt (by linarith)
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hy0]
  exact (div_le_div_of_nonneg_right (ha.trans (by linarith)) hy0.le).trans_lt hsmall

#print axioms spectralPrincipalRoot_imaginary
#print axioms norm_imaginary_spectral_error
#print axioms abs_re_imaginary_spectral_sub_sqrt_le
#print axioms tendsto_re_imaginary_spectral_atTop
#print axioms tendsto_re_imaginary_spectral_div_id_zero

end Cantor.InverseSpectral.Realization.Boundary
