module

public import Cantor.InverseSpectral.Comb.FiniteNormalization.CompactMeasure
public import Cantor.Operators.CompactCauchyTail

/-! # The finite-comb lift has zero constant and a positive linear term

Pure imaginary-axis values force the real constant to vanish. Compact
Cauchy-transform decay, reused from `Operators.CompactCauchyTail`, then
shows that a zero linear coefficient contradicts the actual proper
infinity behavior of the original conformal map.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane MeasureTheory
open scoped Topology

variable {J : Type*} [Finite J] (D : Comb.Data J)

theorem squarePickLift_constant_zero {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ))
    {mu : Measure ℝ} [IsFiniteMeasure mu] {alpha beta : ℝ}
    (hrep : ∀ z ∈ upperHalfPlaneSet,
      squarePickLift F z = (alpha:ℂ)+(beta:ℂ)*z+resolventTransform mu z) : alpha = 0 := by
  have hbound (n : ℕ) : |alpha| ≤ mu.real univ/((n:ℝ)+1) := by
    let y : ℝ := (n:ℝ)+1
    have hy : 0 < y := by dsimp [y];positivity
    have hi := congrArg Complex.re (hrep ((y:ℂ)*I) (by simpa using hy))
    simp only [D.squarePickLift_imaginary_re_zero hFc hFd hFU hF0 hFinf,
      Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.mul_I_re,
      Complex.ofReal_im,neg_zero,mul_zero,sub_zero,add_zero] at hi
    norm_num at hi
    have heq : alpha = -(resolventTransform mu ((y:ℂ)*I)).re := by linarith
    rw [heq,abs_neg]
    apply (Complex.abs_re_le_norm _).trans
    have h := norm_resolventTransform_le (μ:=mu) (z:=(y:ℂ)*I) (by simpa using hy.ne')
    simpa [abs_of_pos hy,div_eq_mul_inv,mul_comm,y] using h
  have hlim : Tendsto (fun n : ℕ => mu.real univ/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,one_div,one_mul,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (mu.real univ))
  have hz : |alpha| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Eventually.of_forall hbound)
  exact abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))

theorem squarePickLift_proper_imaginary {F : ℂ → ℂ}
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ)) :
    Tendsto (fun y : ℝ => squarePickLift F ((y:ℂ)*I)) atTop (cobounded ℂ) := by
  have harg : Tendsto (fun y : ℝ => ((-(y^2):ℝ):ℂ)) atTop
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) := by
    apply tendsto_inf.mpr
    constructor
    · rw [← tendsto_norm_atTop_iff_cobounded]
      have habs (y : ℝ) : |y^2| = y^2 := abs_of_nonneg (sq_nonneg y)
      simpa only [Complex.norm_real,Real.norm_eq_abs,abs_neg,habs,Real.rpow_two] using
        (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2))
    · exact tendsto_principal.mpr (Eventually.of_forall (fun y => by
        change 0 ≤ (((-(y^2):ℝ):ℂ)).im
        norm_num [← Complex.ofReal_pow]))
  apply (hFinf.comp harg).congr
  intro y
  rw [squarePickLift_of_re_nonneg F (by simp)]
  change F (((-(y^2):ℝ):ℂ)) = F (((y:ℂ)*I)^2)
  apply congrArg F
  apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im]

theorem exists_squarePickLift_positive_representation {F : ℂ → ℂ}
    (hFc : ContinuousOn F {z | 0 ≤ z.im})
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0)
    (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ)) :
    ∃ (mu : Measure ℝ) (beta B : ℝ), IsFiniteMeasure mu ∧ 0 < B ∧ 0 < beta ∧
      mu (Icc (-B) B)ᶜ = 0 ∧ ∀ z ∈ upperHalfPlaneSet,
        squarePickLift F z = (beta:ℂ)*z+resolventTransform mu z := by
  obtain ⟨mu,alpha,beta,B,hmu,hB,hbeta,hs,hrep⟩ :=
    D.exists_squarePickLift_compact_representation hFc hFd hFU hF0 hFinf
  letI : IsFiniteMeasure mu := hmu
  have ha := D.squarePickLift_constant_zero hFc hFd hFU hF0 hFinf hrep
  have hrep' : ∀ z ∈ upperHalfPlaneSet,
      squarePickLift F z = (beta:ℂ)*z+resolventTransform mu z := by
    simpa only [ha,Complex.ofReal_zero,zero_add] using hrep
  refine ⟨mu,beta,B,hmu,hB,lt_of_le_of_ne hbeta ?_,hs,hrep'⟩
  intro hb
  have hproper := squarePickLift_proper_imaginary hFinf
  have haxis := tendsto_ofReal_mul_I_cobounded_inf_principal_upperHalfPlaneSet
  have hdecay := (Cantor.Operators.tendsto_resolventTransform_cobounded_of_compact_support
    mu hB.le hs).comp (haxis.mono_right inf_le_left)
  have hzero : Tendsto (fun y : ℝ => squarePickLift F ((y:ℂ)*I)) atTop (𝓝 0) := by
    apply hdecay.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    simpa only [Function.comp_apply,← hb,Complex.ofReal_zero,zero_mul,zero_add] using
      (hrep' ((y:ℂ)*I) (by simpa using hy)).symm
  have hbig := (tendsto_norm_cobounded_atTop.comp hproper).eventually_gt_atTop 1
  have hsmall := hzero.norm.eventually (gt_mem_nhds (by norm_num : ‖(0:ℂ)‖ < 1))
  obtain ⟨y,hy,hz⟩ := (hbig.and hsmall).exists
  exact hy.not_gt hz

#print axioms squarePickLift_constant_zero
#print axioms squarePickLift_proper_imaginary
#print axioms exists_squarePickLift_positive_representation

end Cantor.InverseSpectral.Comb.Data
