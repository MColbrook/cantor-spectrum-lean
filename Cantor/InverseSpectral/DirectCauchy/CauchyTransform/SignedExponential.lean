module

public import TauCeti.Analysis.Fourier.ExpNegAbs
public import TauCeti.Analysis.SpecialFunctions.Exp.Oscillation
public import TauCeti.Analysis.Complex.Coordinates
public import Mathlib.Basic.Real.Sign

/-! # The actual Fourier transform of the signed two-sided exponential

This adapts the canonical Tau Ceti `Analysis/Fourier/ExpNegAbs.lean`
half-line integration proof, with attribution to the Tau Ceti
contributors. The signed variant supplies the missing explicit
conjugate Poisson multiplier. Every integral and identity is literal.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy.CauchyTransform

open Complex Filter MeasureTheory Set TauCeti
open scoped FourierTransform Real

def signedExponential (a x : ℝ) : ℂ :=
  (Real.sign x:ℂ)*(Real.exp (-(a*|x|)):ℂ)

theorem measurable_realSign_complex : Measurable (fun x : ℝ => (Real.sign x:ℂ)) := by
  unfold Real.sign
  exact Complex.continuous_ofReal.measurable.comp
    (Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const))

theorem norm_realSign_complex_le_one (x : ℝ) : ‖(Real.sign x:ℂ)‖≤1 := by
  rcases Real.sign_apply_eq x with h|h|h <;> simp [h]

theorem integral_signed_exp_pair {a : ℝ} (ha : 0<a) (b : ℝ) :
    (∫x : ℝ,(Real.sign x:ℂ)*
      (Complex.exp ((b:ℂ)*x*I)*(Real.exp (-(a*|x|)):ℂ)))=
      ((2*b:ℝ):ℂ)*I/((a^2+b^2:ℝ):ℂ) := by
  have hre1 : ((a:ℂ)+b*I).re=a := by simp
  have hre2 : (-(a:ℂ)+b*I).re= -a := by simp
  have hxn : ∀ᵐ(x : ℝ)∂volume,x≠0 := by simp [ae_iff]
  have hm : (fun x : ℝ => (Real.sign x:ℂ)*
        (Complex.exp ((b:ℂ)*x*I)*(Real.exp (-(a*|x|)):ℂ)))=ᵐ[volume.restrict (Iic 0)]
      (fun x : ℝ => -Complex.exp (((a:ℂ)+b*I)*x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae hxn] with x hx hx0
    have hneg : x<0 := lt_of_le_of_ne hx hx0
    have hxa : -(a*|x|)=a*x := by rw [abs_of_neg hneg];ring
    rw [Real.sign_of_neg hneg]
    simpa only [hxa,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] using!
      congrArg Neg.neg (exp_mul_I_mul_ofReal_exp_mul b a x)
  have hp : EqOn (fun x : ℝ => (Real.sign x:ℂ)*
        (Complex.exp ((b:ℂ)*x*I)*(Real.exp (-(a*|x|)):ℂ)))
      (fun x : ℝ => Complex.exp ((-(a:ℂ)+b*I)*x)) (Ioi 0) := by
    intro x hx
    dsimp only
    have hpos : 0<x := hx
    have hxa : -(a*|x|)= -a*x := by rw [abs_of_pos hpos];ring
    rw [Real.sign_of_pos hpos]
    simpa only [hxa,Complex.ofReal_neg,Complex.ofReal_one,one_mul] using!
      exp_mul_I_mul_ofReal_exp_mul b (-a) x
  have hbase := integrable_exp_mul_I_mul_exp_neg_mul_abs ha b
  have hint := hbase.bdd_mul measurable_realSign_complex.aestronglyMeasurable
    (Eventually.of_forall norm_realSign_complex_le_one)
  rw [←intervalIntegral.integral_Iic_add_Ioi (b:=0) hint.integrableOn hint.integrableOn,
    integral_congr_ae hm,setIntegral_congr_fun measurableSet_Ioi hp,integral_neg,
    integral_exp_mul_complex_Iic (by rw [hre1];exact ha),
    integral_exp_mul_complex_Ioi (by rw [hre2];linarith)]
  have hprod : ((a:ℂ)+b*I)*(-(a:ℂ)+b*I)= -((a:ℂ)^2+(b:ℂ)^2) := by
    linear_combination ((b:ℂ)^2)*I_sq
  have hne1 := Complex.ofReal_add_mul_I_ne_zero ha.ne' b
  have hne2 : -(a:ℂ)+b*I≠0 := by
    simpa using! Complex.ofReal_add_mul_I_ne_zero (neg_ne_zero.mpr ha.ne') b
  have hden : ((a^2+b^2:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by positivity)
  push_cast at hden
  push_cast
  simp only [mul_zero,Complex.exp_zero]
  field_simp [hne1,hne2,hden]
  linear_combination (-2*(b:ℂ)*I)*hprod

theorem fourier_signedExponential {a : ℝ} (ha : 0<a) (xi : ℝ) :
    𝓕 (signedExponential a) xi=
      (((-4*Real.pi*xi:ℝ):ℂ)*I)/((a^2+(2*Real.pi*xi)^2:ℝ):ℂ) := by
  rw [Real.fourier_eq']
  calc
    _=∫x : ℝ,(Real.sign x:ℂ)*
        (Complex.exp (((-(2*Real.pi*xi):ℝ):ℂ)*x*I)*(Real.exp (-(a*|x|)):ℂ)) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by
        change Complex.exp ((↑(-2*Real.pi*(inner ℝ x xi:ℝ))*I)) • signedExponential a x=_
        rw [smul_eq_mul]
        dsimp only [signedExponential]
        have he : Complex.exp ((↑(-2*Real.pi*(inner ℝ x xi:ℝ))*I))=
            Complex.exp (((-(2*Real.pi*xi):ℝ):ℂ)*x*I) := by
          congr 1
          push_cast [RCLike.inner_apply,starRingEnd_apply,star_trivial]
          ring
        rw [he]
        ring)
    _=_ := by
      rw [integral_signed_exp_pair ha]
      push_cast
      ring_nf

#print axioms measurable_realSign_complex
#print axioms norm_realSign_complex_le_one
#print axioms integral_signed_exp_pair
#print axioms fourier_signedExponential

end Cantor.InverseSpectral.DirectCauchy.CauchyTransform
