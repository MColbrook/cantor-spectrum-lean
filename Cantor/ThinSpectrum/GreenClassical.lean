module

public import Cantor.ThinSpectrum.ExponentialFloquetBounds
public import Cantor.ThinSpectrum.L2ClassicalGraph
public import TauCeti.MeasureTheory.Integral.Exp.Decay
public import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# The actual classical Green integral for two Hill solutions

The two improper integrals below are differentiated using the canonical
fundamental theorem for tail integrals. Constancy of the actual Wronskian
gives the inhomogeneous Schrödinger equation. These intermediate statements
explicitly require integrability of the two weighted forcing terms.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open MeasureTheory Set

def hillWronskian (u v : ℝ → ℂ) : ℂ := u 0*deriv v 0-deriv u 0*v 0

def hillGreen (u v f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (v x*(∫ t in Iic x, u t*f t)+u x*(∫ t in Ioi x, v t*f t))/hillWronskian u v

def hillGreenD (u v f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (deriv v x*(∫ t in Iic x, u t*f t)+deriv u x*(∫ t in Ioi x, v t*f t))/
    hillWronskian u v

theorem hasDerivAt_integral_Iic_of_integrable {f : ℝ → ℂ}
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

theorem hillGreen_hasDerivAt {V : ℝ → ℝ} {E : ℝ} {u v f : ℝ → ℂ}
    (hu : TauCeti.IsHillSolution (fun x => -V x) (E:ℂ) u)
    (hv : TauCeti.IsHillSolution (fun x => -V x) (E:ℂ) v)
    (hf : Continuous f) (huf : Integrable (fun t => u t*f t))
    (hvf : Integrable (fun t => v t*f t)) (x : ℝ) :
    HasDerivAt (hillGreen u v f) (hillGreenD u v f x) x := by
  have hl := hasDerivAt_integral_Iic_of_integrable huf (hu.continuous.mul hf) x
  have hr := (hvf.integrableOn (s := Ioi (x-1))).hasDerivAt_integral_Ioi
    (hv.continuous.mul hf).continuousAt (sub_one_lt x)
  have hd := (((hv.hasDerivAt x).mul hl).add ((hu.hasDerivAt x).mul hr)).div_const
    (hillWronskian u v)
  change HasDerivAt (fun s =>
    (v s*(∫ t in Iic s, u t*f t)+u s*(∫ t in Ioi s, v t*f t))/hillWronskian u v)
    (hillGreenD u v f x) x
  convert hd using 1
  dsimp [hillGreenD]
  ring

theorem hillGreenD_hasDerivAt {V : ℝ → ℝ} {E : ℝ} {u v f : ℝ → ℂ}
    (hu : TauCeti.IsHillSolution (fun x => -V x) (E:ℂ) u)
    (hv : TauCeti.IsHillSolution (fun x => -V x) (E:ℂ) v)
    (hW : hillWronskian u v≠0) (hf : Continuous f)
    (huf : Integrable (fun t => u t*f t)) (hvf : Integrable (fun t => v t*f t))
    (x : ℝ) :
    HasDerivAt (hillGreenD u v f)
      (((V x:ℂ)-(E:ℂ))*hillGreen u v f x+f x) x := by
  have hl := hasDerivAt_integral_Iic_of_integrable huf (hu.continuous.mul hf) x
  have hr := (hvf.integrableOn (s := Ioi (x-1))).hasDerivAt_integral_Ioi
    (hv.continuous.mul hf).continuousAt (sub_one_lt x)
  have hd := (((hv.hasDerivAt_deriv x).mul hl).add
    ((hu.hasDerivAt_deriv x).mul hr)).div_const (hillWronskian u v)
  have hw : u x*deriv v x-deriv u x*v x=hillWronskian u v := hu.wronskian_eq hv x 0
  change HasDerivAt (fun s =>
    (deriv v s*(∫ t in Iic s, u t*f t)+deriv u s*(∫ t in Ioi s, v t*f t))/
      hillWronskian u v) _ x
  convert hd using 1
  dsimp [hillGreenD,hillGreen]
  push_cast
  field_simp [hW]
  linear_combination -(f x)*hw

#print axioms hasDerivAt_integral_Iic_of_integrable
#print axioms hillGreen_hasDerivAt
#print axioms hillGreenD_hasDerivAt

end Cantor.ThinSpectrum
