module

public import Cantor.InverseSpectral.Realization.AngularMotion
public import Cantor.Operators.PickRiccati

/-! # The constructed finite Weyl coefficient has the Pick sign everywhere

Its imaginary part is an actual continuous observable of the constructed
finite Abel torus. Backward Riccati positivity and genuine Bohr recurrence
extend the initial Pick sign to the whole line. No almost-periodicity or
sign hypothesis is added for the angular coefficient itself.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open scoped BoundedContinuousFunction

variable {N : ℕ} (D : FiniteGapData N)

def angularWeylImag (z c : ℂ) (hz : z.im≠0) : C((Fin N → ℝ),ℝ) :=
  ⟨fun theta => ((D.angularGreenNumeratorDerivative z theta+c)/
    (2*D.angularGreenNumerator z theta)).im,
    Complex.continuous_im.comp
      ((D.continuous_angularGreenNumeratorDerivative z |>.add continuous_const).div
        (continuous_const.mul (D.continuous_angularGreenNumerator z))
        (fun theta => mul_ne_zero (by norm_num) (D.angularGreenNumerator_ne_zero hz theta)))⟩

theorem angularWeylImag_add_anglePeriod (z c : ℂ) (hz : z.im≠0)
    (theta : Fin N → ℝ) (n : Fin N → ℤ) :
    D.angularWeylImag z c hz (theta+D.anglePeriod n)=D.angularWeylImag z c hz theta := by
  change ((D.angularGreenNumeratorDerivative z (theta+D.anglePeriod n)+c)/
    (2*D.angularGreenNumerator z (theta+D.anglePeriod n))).im=_
  rw [D.angularGreenNumeratorDerivative_add_anglePeriod,D.angularGreenNumerator_add_anglePeriod]
  rfl

def weylImaginaryPart (z c : ℂ) (hz : z.im≠0) : ℝ →ᵇ ℝ :=
  D.abelObservable (D.angularWeylImag z c hz) (D.angularWeylImag_add_anglePeriod z c hz)
    (physicalDirection N)

theorem weylImaginaryPart_apply (z c : ℂ) (hz : z.im≠0) (x : ℝ) :
    D.weylImaginaryPart z c hz x=(D.weylCoefficient z c x).im := by
  rw [weylImaginaryPart,D.abelObservable_apply]
  change ((D.angularGreenNumeratorDerivative z (D.angleOrbit x)+c)/
    (2*D.angularGreenNumerator z (D.angleOrbit x))).im=_
  rw [← D.greenNumeratorDerivative_eq_angular,← D.greenNumerator_eq_angular]
  rfl

theorem bohrAlmostPeriodic_weylImaginaryPart (z c : ℂ) (hz : z.im≠0) :
    Cantor.BohrAlmostPeriodic (D.weylImaginaryPart z c hz) :=
  D.bohrAlmostPeriodic_abelObservable _ _ _

theorem weylCoefficient_im_nonneg_of_initial {z c : ℂ} (hz : 0<z.im)
    (hc : c^2 = -4*D.complexCurve z) (hzero : 0≤(D.weylCoefficient z c 0).im)
    (x : ℝ) : 0≤(D.weylCoefficient z c x).im := by
  have hleft : ∀y : ℝ, y≤0 → 0≤D.weylImaginaryPart z c hz.ne' y := by
    intro y hy
    rw [D.weylImaginaryPart_apply]
    exact Cantor.Operators.riccati_im_nonneg_of_nonpos
      (D.hasDerivAt_weylCoefficient hz.ne' hc) hz hzero hy
  have h := bohr_nonneg_of_left (D.bohrAlmostPeriodic_weylImaginaryPart z c hz.ne') hleft x
  simpa only [D.weylImaginaryPart_apply] using h

theorem weylCoefficient_im_nonpos_of_initial {z c : ℂ} (hz : 0<z.im)
    (hc : c^2 = -4*D.complexCurve z) (hzero : (D.weylCoefficient z c 0).im≤0)
    (x : ℝ) : (D.weylCoefficient z c x).im≤0 := by
  have hright : ∀y : ℝ, 0≤y → D.weylImaginaryPart z c hz.ne' y≤0 := by
    intro y hy
    rw [D.weylImaginaryPart_apply]
    exact Cantor.Operators.riccati_im_nonpos_of_nonneg
      (D.hasDerivAt_weylCoefficient hz.ne' hc) hz hzero hy
  have h := bohr_nonpos_of_right (D.bohrAlmostPeriodic_weylImaginaryPart z c hz.ne') hright x
  simpa only [D.weylImaginaryPart_apply] using h

#print axioms angularWeylImag_add_anglePeriod
#print axioms weylImaginaryPart_apply
#print axioms bohrAlmostPeriodic_weylImaginaryPart
#print axioms weylCoefficient_im_nonneg_of_initial
#print axioms weylCoefficient_im_nonpos_of_initial

end Cantor.InverseSpectral.Realization.FiniteGapData
