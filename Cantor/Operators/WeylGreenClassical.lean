module

public import Cantor.Operators.RiccatiWeyl
public import Mathlib.Analysis.Calculus.MeanValue
public import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Actual compact-forcing Green calculus from two classical Weyl solutions

The sign convention here solves (−d²/dx²+q−z)G=f, so G''=(q−z)G−f.
The canonical partial-operator resolvent is (z−A)⁻¹, and consequently this
Green action will identify with its negative. The tail-integral FTC proof
adapts the independently written ThinSpectrum.GreenClassical proof, with
attribution to the interval_merging AI agent; the energy is genuinely complex.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory Set

def weylWronskian (u du v dv : ℝ → ℂ) : ℂ := u 0*dv 0-du 0*v 0

theorem weylWronskian_constant {u du v dv : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (((q x:ℂ)-z)*u x) x)
    (hv : ∀ x, HasDerivAt v (dv x) x)
    (hdv : ∀ x, HasDerivAt dv (((q x:ℂ)-z)*v x) x) (x : ℝ) :
    u x*dv x-du x*v x=weylWronskian u du v dv := by
  have hder (t : ℝ) : HasDerivAt (fun s => u s*dv s-du s*v s) 0 t := by
    have h := ((hu t).mul (hdv t)).sub ((hdu t).mul (hv t))
    convert h using 1
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hder t).differentiableAt)
    (fun t => (hder t).deriv) x 0

def weylGreenAction (u du v dv f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((v x*(∫ t in Iic x, u t*f t)+u x*(∫ t in Ioi x, v t*f t))/
    weylWronskian u du v dv)

def weylGreenDerivative (u du v dv f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((dv x*(∫ t in Iic x, u t*f t)+du x*(∫ t in Ioi x, v t*f t))/
    weylWronskian u du v dv)

theorem hasDerivAt_integral_Iic_weyl {f : ℝ → ℂ}
    (hf : Integrable f) (hc : Continuous f) (x : ℝ) :
    HasDerivAt (fun s => ∫ t in Iic s, f t) (f x) x := by
  have ht := (hf.integrableOn (s := Ioi (x-1))).hasDerivAt_integral_Ioi
    hc.continuousAt (sub_one_lt x)
  have heq : (fun s => (∫ t : ℝ, f t)-(∫ t in Ioi s, f t))=
      (fun s => ∫ t in Iic s, f t) := by
    funext s
    have hi := intervalIntegral.integral_Iic_add_Ioi (hf.integrableOn (s := Iic s))
      (hf.integrableOn (s := Ioi s))
    exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using hi.symm)
  rw [← heq]
  simpa only [neg_neg] using ht.const_sub (∫ t : ℝ, f t)

theorem hasDerivAt_weylGreenAction {u du v dv f : ℝ → ℂ}
    (hu : ∀ x, HasDerivAt u (du x) x) (hv : ∀ x, HasDerivAt v (dv x) x)
    (hf : Continuous f) (huf : Integrable (fun t => u t*f t))
    (hvf : Integrable (fun t => v t*f t)) (x : ℝ) :
    HasDerivAt (weylGreenAction u du v dv f) (weylGreenDerivative u du v dv f x) x := by
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have hl := hasDerivAt_integral_Iic_weyl huf (huc.mul hf) x
  have hr := (hvf.integrableOn (s := Ioi (x-1))).hasDerivAt_integral_Ioi
    (hvc.mul hf).continuousAt (sub_one_lt x)
  have hd := ((((hv x).mul hl).add ((hu x).mul hr)).div_const
    (weylWronskian u du v dv)).neg
  convert hd using 1
  · rfl
  · dsimp [weylGreenDerivative]
    ring

theorem hasDerivAt_weylGreenDerivative {u du v dv f : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (((q x:ℂ)-z)*u x) x)
    (hv : ∀ x, HasDerivAt v (dv x) x)
    (hdv : ∀ x, HasDerivAt dv (((q x:ℂ)-z)*v x) x)
    (hW : weylWronskian u du v dv ≠ 0) (hf : Continuous f)
    (huf : Integrable (fun t => u t*f t)) (hvf : Integrable (fun t => v t*f t)) (x : ℝ) :
    HasDerivAt (weylGreenDerivative u du v dv f)
      (((q x:ℂ)-z)*weylGreenAction u du v dv f x-f x) x := by
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have hl := hasDerivAt_integral_Iic_weyl huf (huc.mul hf) x
  have hr := (hvf.integrableOn (s := Ioi (x-1))).hasDerivAt_integral_Ioi
    (hvc.mul hf).continuousAt (sub_one_lt x)
  have hd := ((((hdv x).mul hl).add ((hdu x).mul hr)).div_const
    (weylWronskian u du v dv)).neg
  have hw := weylWronskian_constant hu hdu hv hdv x
  convert hd using 1
  · rfl
  · dsimp [weylGreenAction,weylGreenDerivative]
    field_simp [hW]
    linear_combination (f x)*hw

end Cantor.Operators

#print axioms Cantor.Operators.weylWronskian_constant
#print axioms Cantor.Operators.hasDerivAt_integral_Iic_weyl
#print axioms Cantor.Operators.hasDerivAt_weylGreenAction
#print axioms Cantor.Operators.hasDerivAt_weylGreenDerivative
