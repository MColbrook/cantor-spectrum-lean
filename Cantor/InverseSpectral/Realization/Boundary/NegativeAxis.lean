module

public import Cantor.InverseSpectral.Realization.Boundary.ClosedSpectralRoot
public import Cantor.InverseSpectral.Realization.Boundary.CompleteExtension
public import Cantor.InverseSpectral.Realization.Boundary.LimitOrigin

/-! # Exact negative-axis values and zero of the genuine spectral extension

The actual closed spectral root identifies negative boundary values with
interior imaginary-axis values of the genuine constructed Pick lift.
Closed-half-plane continuity and its already proved origin approach force
the spectral extension's value at zero to be exactly zero. The actual
physical-budget error then gives every point of the positive imaginary
axis as a negative spectral-boundary value.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane Metric
open scoped Topology

variable {Theta F : ℂ→ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
  (hpull : EqOn Theta (F ∘ spectralPrincipalRoot) upperHalfPlaneSet)
  (hlim : ∀x : ℝ,Tendsto Theta (𝓝[upperHalfPlaneSet] (x:ℂ))
    (𝓝 (spectralLimitExtension Theta (x:ℂ))))

include hF hpull hlim

theorem spectralLimitExtension_negative_value {y : ℝ} (hy : 0<y) :
    spectralLimitExtension Theta ((-(y^2):ℝ):ℂ)=F ((y:ℂ)*I) := by
  have hr := tendsto_spectralPrincipalRoot_upper_boundary ((-(y^2):ℝ):ℂ)
  rw [closedUpperSpectralRoot_negative_square hy] at hr
  have hw : (y:ℂ)*I∈upperHalfPlaneSet := by simpa using hy
  have hFT := ((hF.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hw)).continuousAt.tendsto).comp hr
  have hTheta : Tendsto Theta (𝓝[upperHalfPlaneSet] ((-(y^2):ℝ):ℂ)) (𝓝 (F ((y:ℂ)*I))) := by
    apply hFT.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hpull hz).symm
  exact tendsto_nhds_unique (hlim (-(y^2))) hTheta

theorem spectralLimitExtension_zero_of_pick_origin
    (hcont : ContinuousOn (spectralLimitExtension Theta) {z : ℂ|0≤z.im})
    (horigin : Tendsto (fun y : ℝ => F ((y:ℂ)*I)) (𝓝[>] 0) (𝓝 0)) :
    spectralLimitExtension Theta 0=0 := by
  have hpath : Tendsto (fun y : ℝ => ((-(y^2):ℝ):ℂ)) (𝓝[>] 0)
      (𝓝[{z : ℂ|0≤z.im}] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun y : ℝ => ((-(y^2):ℝ):ℂ)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact Eventually.of_forall (fun y => by
        change 0≤(((-(y^2):ℝ):ℂ)).im
        simp only [Complex.ofReal_im,le_refl])
  have hExt := ((hcont 0 (by simp)).tendsto).comp hpath
  have hzero : Tendsto (fun y : ℝ => spectralLimitExtension Theta ((-(y^2):ℝ):ℂ))
      (𝓝[>] 0) (𝓝 0) := by
    apply horigin.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (spectralLimitExtension_negative_value hF hpull hlim hy).symm
  exact tendsto_nhds_unique hExt hzero

theorem spectralLimitExtension_negative_re_zero
    (haxis : ∀y : ℝ,0<y → (F ((y:ℂ)*I)).re=0)
    (hzero : spectralLimitExtension Theta 0=0) {x : ℝ} (hx : x≤0) :
    (spectralLimitExtension Theta (x:ℂ)).re=0 := by
  by_cases hx0 : x=0
  · simp [hx0,hzero]
  have hxneg : x<0 := lt_of_le_of_ne hx hx0
  have hy : 0<Real.sqrt (-x) := Real.sqrt_pos.mpr (neg_pos.mpr hxneg)
  have hsq : -(Real.sqrt (-x)^2)=x := by
    rw [Real.sq_sqrt (neg_nonneg.mpr hx),neg_neg]
  have hvalue := spectralLimitExtension_negative_value hF hpull hlim hy
  rw [hsq] at hvalue
  rw [hvalue]
  exact haxis _ hy

theorem norm_spectralLimitExtension_negative_sub_sqrt {G y : ℝ}
    (hbound : ∀w∈upperHalfPlaneSet,‖F w-w‖≤G/(2*w.im)) (hy : 0<y) :
    ‖spectralLimitExtension Theta ((-(y^2):ℝ):ℂ)-(y:ℂ)*I‖≤G/(2*y) := by
  rw [spectralLimitExtension_negative_value hF hpull hlim hy]
  simpa using hbound ((y:ℂ)*I) (by simpa using hy)

theorem exists_negative_spectral_preimage_of_imaginary
    (hcont : ContinuousOn (spectralLimitExtension Theta) {z : ℂ|0≤z.im})
    (horigin : Tendsto (fun y : ℝ => F ((y:ℂ)*I)) (𝓝[>] 0) (𝓝 0))
    (haxis : ∀y : ℝ,0<y → (F ((y:ℂ)*I)).re=0) {G : ℝ}
    (hbound : ∀w∈upperHalfPlaneSet,‖F w-w‖≤G/(2*w.im))
    {r : ℝ} (hr : 0≤r) :
    ∃x : ℝ,x≤0 ∧ spectralLimitExtension Theta (x:ℂ)=(r:ℂ)*I := by
  have hzero := spectralLimitExtension_zero_of_pick_origin hF hpull hlim hcont horigin
  let Y : ℝ := r+|G|+1
  have hY : 0<Y := by dsimp [Y];positivity
  have hY1 : 1≤Y := by dsimp [Y];linarith [abs_nonneg G]
  have hcoef : G/(2*Y)≤|G| := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hY)).mpr
    nlinarith [le_abs_self G,abs_nonneg G]
  let g : ℝ→ℝ := fun y => (spectralLimitExtension Theta ((-(y^2):ℝ):ℂ)).im
  have hg : Continuous g := Complex.continuous_im.comp
    (hcont.comp_continuous (by fun_prop : Continuous (fun y : ℝ => ((-(y^2):ℝ):ℂ)))
      (fun y => by
        change 0≤(((-(y^2):ℝ):ℂ)).im
        simp only [Complex.ofReal_im,le_refl]))
  have hg0 : g 0=0 := by simp [g,hzero]
  have hGY : r≤g Y := by
    have hb := norm_spectralLimitExtension_negative_sub_sqrt hF hpull hlim hbound hY
    have him := (Complex.abs_im_le_norm
      (spectralLimitExtension Theta ((-(Y^2):ℝ):ℂ)-(Y:ℂ)*I)).trans hb
    simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,
      Complex.I_re,mul_one,mul_zero,add_zero,abs_le] at him
    change r≤(spectralLimitExtension Theta ((-(Y^2):ℝ):ℂ)).im
    dsimp only [Y] at him hcoef ⊢
    linarith [him.1]
  obtain ⟨y,hy,hyr⟩ := intermediate_value_Icc hY.le hg.continuousOn (by
    simpa only [hg0] using (show r∈Icc (0:ℝ) (g Y) from ⟨hr,hGY⟩))
  refine ⟨-(y^2),neg_nonpos.mpr (sq_nonneg _),?_⟩
  have hre : (spectralLimitExtension Theta ((-(y^2):ℝ):ℂ)).re=0 := by
    rcases eq_or_lt_of_le hy.1 with heq | hpos
    · have hy0 : y=0 := heq.symm
      simp [hy0,hzero]
    · rw [spectralLimitExtension_negative_value hF hpull hlim hpos]
      exact haxis y hpos
  apply Complex.ext
  · simpa using hre
  · simpa only [g,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,
      Complex.I_re,mul_one,mul_zero,add_zero] using hyr

#print axioms spectralLimitExtension_negative_value
#print axioms spectralLimitExtension_zero_of_pick_origin
#print axioms spectralLimitExtension_negative_re_zero
#print axioms norm_spectralLimitExtension_negative_sub_sqrt
#print axioms exists_negative_spectral_preimage_of_imaginary

end Cantor.InverseSpectral.Realization.Boundary
