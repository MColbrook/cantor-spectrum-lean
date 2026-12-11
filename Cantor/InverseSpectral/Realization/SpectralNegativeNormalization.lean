module

public import Cantor.InverseSpectral.Realization.InfiniteSpectralMapLimit

/-! # Exact negative spectral-ray normalization of the constructed limit

The principal square root of the actual negative energy `−y²` is proved
to be `iy`, for positive `y`. The actual Pick-limit estimate therefore
gives the physical square-root coefficient one on the negative spectral
ray, with a quantitative vanishing error. No asymptotic assumption is
made about a spectral map.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization

open Bornology Complex Filter Set UpperHalfPlane
open scoped Topology

theorem spectralPrincipalRoot_negative_square {y : ℝ} (hy : 0<y) :
    spectralPrincipalRoot ((-(y^2):ℝ):ℂ)=(y:ℂ)*I := by
  have hz : -(y^2)<0 := neg_neg_of_pos (sq_pos_of_pos hy)
  have harg : Complex.arg ((-(y^2):ℝ):ℂ)=Real.pi := Complex.arg_ofReal_of_neg hz
  have harg' : Complex.arg (-(y:ℂ)^2)=Real.pi := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_pow] using harg
  have hre : (spectralPrincipalRoot ((-(y^2):ℝ):ℂ)).re=0 := by
    norm_num [spectralPrincipalRoot,Complex.exp_re,Complex.div_re,Complex.div_im,Complex.log_im,harg']
  have him : 0<(spectralPrincipalRoot ((-(y^2):ℝ):ℂ)).im := by
    norm_num [spectralPrincipalRoot,Complex.exp_im,Complex.div_re,Complex.div_im,Complex.log_im,harg']
    exact Real.exp_pos _
  have hs := congrArg Complex.re (spectralPrincipalRoot_sq
    (z:=((-(y^2):ℝ):ℂ)) (by exact_mod_cast hz.ne))
  rw [pow_two] at hs
  simp only [Complex.mul_re,Complex.ofReal_re,hre] at hs
  have heq : (spectralPrincipalRoot ((-(y^2):ℝ):ℂ)).im=y := by nlinarith
  apply Complex.ext
  · simpa using hre
  · simpa using heq

theorem norm_spectralPullback_negative_sub_sqrt {F : ℂ→ℂ} {G y : ℝ}
    (hbound : ∀w∈upperHalfPlaneSet, ‖F w-w‖≤G/(2*w.im)) (hy : 0<y) :
    ‖(F ∘ spectralPrincipalRoot) ((-(y^2):ℝ):ℂ)-(y:ℂ)*I‖≤G/(2*y) := by
  simp only [Function.comp_apply,spectralPrincipalRoot_negative_square hy]
  simpa using hbound ((y:ℂ)*I) (by simpa using hy)

theorem tendsto_spectralPullback_negative_div_sqrt {F : ℂ→ℂ} {G : ℝ}
    (hbound : ∀w∈upperHalfPlaneSet, ‖F w-w‖≤G/(2*w.im)) :
    Tendsto (fun y : ℝ => (F ∘ spectralPrincipalRoot) ((-(y^2):ℝ):ℂ)/((y:ℂ)*I))
      atTop (𝓝 1) := by
  apply (tendsto_infinitePickLift_div_imaginary hbound).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  simp only [Function.comp_apply,spectralPrincipalRoot_negative_square hy]

theorem tendsto_spectralPullback_negative_cobounded {F : ℂ→ℂ}
    (hIm : ∀w∈upperHalfPlaneSet, w.im≤(F w).im) :
    Tendsto (fun y : ℝ => (F ∘ spectralPrincipalRoot) ((-(y^2):ℝ):ℂ)) atTop (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  apply tendsto_atTop_mono' atTop (f₁:=fun y : ℝ => y) _ tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  simp only [Function.comp_apply,spectralPrincipalRoot_negative_square hy]
  have hpos : (y:ℂ)*I∈upperHalfPlaneSet := by simpa using hy
  calc
    y = ((y:ℂ)*I).im := by simp
    _ ≤ (F ((y:ℂ)*I)).im := hIm _ hpos
    _ ≤ |(F ((y:ℂ)*I)).im| := le_abs_self _
    _ ≤ ‖F ((y:ℂ)*I)‖ := Complex.abs_im_le_norm _

#print axioms spectralPrincipalRoot_negative_square
#print axioms norm_spectralPullback_negative_sub_sqrt
#print axioms tendsto_spectralPullback_negative_div_sqrt
#print axioms tendsto_spectralPullback_negative_cobounded

end Cantor.InverseSpectral.Realization
