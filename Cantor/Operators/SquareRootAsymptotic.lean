module

public import Cantor.InverseSpectral.Comb.Domain
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import all Mathlib.Basic.Complex.Basic

/-! # Genuine infinity consequences of square-root normalization

The only analytic input is the actual quotient F(z)/z^(1/2) tending to one
through the upper half-plane. It implies properness there and constructs
an image point in any actual summable-height quadrant comb. No interior
point or positive-coordinate hypothesis is supplied.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Bornology Complex Filter Set
open scoped Topology BigOperators

theorem tendsto_cobounded_of_div_tendsto_nonzero
    {α : Type*} {l : Filter α} {F G : α→ℂ} {c : ℂ}
    (hquot : Tendsto (fun x=>F x/G x) l (𝓝 c)) (hc : c≠0)
    (hG : Tendsto G l (cobounded ℂ)) : Tendsto F l (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have hnormG := tendsto_norm_cobounded_atTop.comp hG
  have hmul := hquot.norm.pos_mul_atTop (norm_pos_iff.mpr hc) hnormG
  apply hmul.congr'
  filter_upwards [hnormG.eventually (eventually_gt_atTop 0)] with x hx
  simpa only [Function.comp_apply,norm_div] using div_mul_cancel₀ ‖F x‖ (ne_of_gt hx)

theorem tendsto_principal_sqrt_cobounded :
    Tendsto (fun z : ℂ=>z^((1/2 : ℝ) : ℂ)) (cobounded ℂ) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simpa only [Complex.norm_cpow_real,Function.comp_def] using
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ)<1/2)).comp tendsto_norm_cobounded_atTop

theorem tendsto_cobounded_of_squareRoot_asymptotic
    {F : ℂ→ℂ}
    (hroot : Tendsto (fun z : ℂ=>F z/z^((1/2 : ℝ) : ℂ))
      (cobounded ℂ⊓𝓟 {z : ℂ | 0<z.im}) (𝓝 1)) :
    Tendsto F (cobounded ℂ⊓𝓟 {z : ℂ | 0<z.im}) (cobounded ℂ) :=
  tendsto_cobounded_of_div_tendsto_nonzero hroot one_ne_zero
    (tendsto_principal_sqrt_cobounded.mono_left inf_le_left)

theorem principal_sqrt_I_coordinates_pos :
    0<(I^((1/2 : ℝ) : ℂ)).re ∧ 0<(I^((1/2 : ℝ) : ℂ)).im := by
  rw [Complex.cpow_ofReal_re,Complex.cpow_ofReal_im]
  simp only [Complex.norm_I,Real.one_rpow,one_mul,Complex.arg_I]
  constructor
  · apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  · apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]

/-- The actual normalized map has the principal square-root direction along
the imaginary ray; both limiting coordinate coefficients are positive. -/
theorem tendsto_squareRoot_normalized_imaginary_ray
    {F : ℂ→ℂ}
    (hroot : Tendsto (fun z : ℂ=>F z/z^((1/2 : ℝ) : ℂ))
      (cobounded ℂ⊓𝓟 {z : ℂ | 0<z.im}) (𝓝 1)) :
    Tendsto (fun r : ℝ=>F ((r : ℂ)*I)/((r^(1/2 : ℝ) : ℝ) : ℂ)) atTop
      (𝓝 (I^((1/2 : ℝ) : ℂ))) := by
  have hnorm : Tendsto (fun r : ℝ=>‖(r : ℂ)*I‖) atTop atTop := by
    have h := tendsto_atTop_mono (fun r : ℝ=>le_abs_self r) tendsto_id
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] using h
  have hray : Tendsto (fun r : ℝ=>(r : ℂ)*I) atTop
      (cobounded ℂ⊓𝓟 {z : ℂ | 0<z.im}) := by
    refine tendsto_inf.mpr ⟨?_,tendsto_principal.mpr ?_⟩
    · rwa [← tendsto_norm_atTop_iff_cobounded]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      simpa only [mem_setOf_eq,Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,
        Complex.ofReal_im,Complex.I_re,mul_zero,add_zero] using hr
  have h := (hroot.comp hray).mul_const (I^((1/2 : ℝ) : ℂ))
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hpow : ((r : ℂ)*I)^((1/2 : ℝ) : ℂ)=
      ((r^(1/2 : ℝ) : ℝ) : ℂ)*(I^((1/2 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_mul_cpow hr.le,← Complex.ofReal_cpow hr.le]
  have hc : I^((1/2 : ℝ) : ℂ)≠0 := by simp
  dsimp only [Function.comp_def]
  rw [hpow]
  field_simp

/-- Both actual coordinate values diverge to positive infinity on the
positive imaginary ray. No positivity assumption on F is needed. -/
theorem tendsto_imaginary_ray_coordinates_of_squareRoot_asymptotic
    {F : ℂ→ℂ}
    (hroot : Tendsto (fun z : ℂ=>F z/z^((1/2 : ℝ) : ℂ))
      (cobounded ℂ⊓𝓟 {z : ℂ | 0<z.im}) (𝓝 1)) :
    Tendsto (fun r : ℝ=>(F ((r : ℂ)*I)).re) atTop atTop ∧
      Tendsto (fun r : ℝ=>(F ((r : ℂ)*I)).im) atTop atTop := by
  have hnorm := tendsto_squareRoot_normalized_imaginary_ray hroot
  have hpow := tendsto_rpow_atTop (by norm_num : (0 : ℝ)<1/2)
  have hre := (Complex.continuous_re.continuousAt.tendsto.comp hnorm).pos_mul_atTop
    principal_sqrt_I_coordinates_pos.1 hpow
  have him := (Complex.continuous_im.continuousAt.tendsto.comp hnorm).pos_mul_atTop
    principal_sqrt_I_coordinates_pos.2 hpow
  constructor
  · apply hre.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hp : r^(1/2 : ℝ)≠0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
    simp only [Function.comp_apply,Complex.div_ofReal_re]
    exact div_mul_cancel₀ _ hp
  · apply him.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hp : r^(1/2 : ℝ)≠0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
    simp only [Function.comp_apply,Complex.div_ofReal_im]
    exact div_mul_cancel₀ _ hp

/-- Every actual summable-height quadrant comb meets the image of a map
with the true leading square-root coefficient one. -/
theorem exists_mem_comb_of_squareRoot_asymptotic
    {F : ℂ→ℂ}
    (hroot : Tendsto (fun z : ℂ=>F z/z^((1/2 : ℝ) : ℂ))
      (cobounded ℂ⊓𝓟 {z : ℂ | 0<z.im}) (𝓝 1))
    {J : Type*} (D : Cantor.InverseSpectral.Comb.Data J) :
    ∃ z : ℂ, 0<z.im ∧ F z∈D.domain := by
  obtain ⟨hre,him⟩ := tendsto_imaginary_ray_coordinates_of_squareRoot_asymptotic hroot
  obtain ⟨r,hr,hre',him'⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and
      ((hre.eventually (eventually_gt_atTop (0 : ℝ))).and
        (him.eventually (eventually_gt_atTop (∑'j,D.height j))))).exists
  refine ⟨(r : ℂ)*I,?_,D.top_strip_subset ⟨hre',him'⟩⟩
  simpa only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,
    Complex.ofReal_im,Complex.I_re,mul_zero,add_zero] using hr
#print axioms tendsto_cobounded_of_div_tendsto_nonzero
#print axioms tendsto_principal_sqrt_cobounded
#print axioms tendsto_cobounded_of_squareRoot_asymptotic
#print axioms principal_sqrt_I_coordinates_pos

#print axioms tendsto_squareRoot_normalized_imaginary_ray
#print axioms tendsto_imaginary_ray_coordinates_of_squareRoot_asymptotic
#print axioms exists_mem_comb_of_squareRoot_asymptotic

end Cantor.Operators

