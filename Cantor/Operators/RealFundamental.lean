module

public import Cantor.Operators.UniformFundamentalBounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import all Mathlib.Basic.Complex.Basic

/-! # Genuine real-energy fundamental solutions and scalar Green coefficients -/

@[expose] public noncomputable section

namespace Cantor.Operators

open Complex MeasureTheory Set TauCeti
open Cantor.InverseSpectral.Realization.ComplexFundamental
open scoped BoundedContinuousFunction ComplexConjugate

theorem complexFlow_star_real {V : ℝ → ℝ} (hV : Continuous V) (E x : ℝ) (v : PhaseSpace) :
    star (flow V (E:ℂ) x v)=flow V (E:ℂ) x (star v) := by
  have h := eq_dysonSeriesLeft_apply (continuous_coefficient_time hV (E:ℂ))
    (w := fun t => star (flow V (E:ℂ) t v)) (fun t => by
      convert! (hasDerivAt_flow_apply hV (E:ℂ) v t).star using 1
      ext <;> simp [coefficient_apply,star_mul,mul_comm]) x
  simpa only [flow,dysonSeriesLeft_zero,one_apply_eq_self] using h

theorem complexCosine_conj_real {V : ℝ → ℝ} (hV : Continuous V) (E x : ℝ) :
    conj (cosine V (E:ℂ) x)=cosine V (E:ℂ) x := by
  have h := congrArg Prod.fst (complexFlow_star_real hV E x (1,0))
  have hp : star ((1,0):PhaseSpace)=((1,0):PhaseSpace) := by ext <;> simp
  rw [hp] at h
  simpa [cosine] using h

theorem complexSine_conj_real {V : ℝ → ℝ} (hV : Continuous V) (E x : ℝ) :
    conj (sine V (E:ℂ) x)=sine V (E:ℂ) x := by
  have h := congrArg Prod.fst (complexFlow_star_real hV E x (0,1))
  have hp : star ((0,1):PhaseSpace)=((0,1):PhaseSpace) := by ext <;> simp
  rw [hp] at h
  simpa [sine] using h

theorem cosineCoefficient_im_zero_real {V : ℝ → ℝ} (hV : Continuous V)
    (f : ℝ → ℂ) (E : ℝ) : (cosineCoefficient V f (E:ℂ)).im=0 := by
  have hleft : conj (∫ x : ℝ, cosine V (E:ℂ) x*star (f x))=
      ∫ x : ℝ, cosine V (E:ℂ) x*f x := by
    rw [← integral_conj]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by simp [map_mul,complexCosine_conj_real hV]
  have hright : conj (∫ x : ℝ, cosine V (E:ℂ) x*f x)=
      ∫ x : ℝ, cosine V (E:ℂ) x*star (f x) := by
    rw [← integral_conj]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by simp [map_mul,complexCosine_conj_real hV]
  apply Complex.conj_eq_iff_im.mp
  rw [cosineCoefficient,map_mul,hleft,hright,mul_comm]

theorem sineCoefficient_im_zero_real {V : ℝ → ℝ} (hV : Continuous V)
    (f : ℝ → ℂ) (E : ℝ) : (sineCoefficient V f (E:ℂ)).im=0 := by
  have hleft : conj (∫ x : ℝ, sine V (E:ℂ) x*star (f x))=
      ∫ x : ℝ, sine V (E:ℂ) x*f x := by
    rw [← integral_conj]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by simp [map_mul,complexSine_conj_real hV]
  have hright : conj (∫ x : ℝ, sine V (E:ℂ) x*f x)=
      ∫ x : ℝ, sine V (E:ℂ) x*star (f x) := by
    rw [← integral_conj]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by simp [map_mul,complexSine_conj_real hV]
  apply Complex.conj_eq_iff_im.mp
  rw [sineCoefficient,map_div₀,map_mul,hleft,hright]
  simp only [map_ofNat]
  ring

theorem crossCoefficient_im_zero_real {V : ℝ → ℝ} (hV : Continuous V)
    (f : ℝ → ℂ) (E : ℝ) : (crossCoefficient V f (E:ℂ)).im=0 := by
  have hcross (x y : ℝ) : conj (crossTerm V (E:ℂ) x y)=crossTerm V (E:ℂ) x y := by
    simp [crossTerm,map_div₀,map_ofNat,complexCosine_conj_real hV,complexSine_conj_real hV]
  have hswap (x y : ℝ) : crossTerm V (E:ℂ) y x=crossTerm V (E:ℂ) x y := by
    simp only [crossTerm,min_comm,max_comm]
  apply Complex.conj_eq_iff_im.mp
  rw [crossCoefficient,← integral_conj]
  calc
    _ = ∫ p : ℝ×ℝ, crossTerm V (E:ℂ) p.swap.1 p.swap.2*
        star (f p.swap.1)*f p.swap.2 ∂(volume.prod volume) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => by
        change conj (crossTerm V (E:ℂ) p.1 p.2*star (f p.1)*f p.2)=
          crossTerm V (E:ℂ) p.2 p.1*star (f p.2)*f p.1
        simp only [map_mul,hcross,hswap]
        simp [mul_comm,mul_assoc]
    _ = _ := integral_prod_swap (μ := volume) (ν := volume)
      (fun p : ℝ×ℝ => crossTerm V (E:ℂ) p.1 p.2*star (f p.1)*f p.2)

end Cantor.Operators

#print axioms Cantor.Operators.complexFlow_star_real
#print axioms Cantor.Operators.complexCosine_conj_real
#print axioms Cantor.Operators.complexSine_conj_real
#print axioms Cantor.Operators.cosineCoefficient_im_zero_real
#print axioms Cantor.Operators.sineCoefficient_im_zero_real
#print axioms Cantor.Operators.crossCoefficient_im_zero_real
