module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# An actual Floquet energy identity

The two real components of a complex Schrödinger solution satisfy the same
real equation. Multiplying by the components and integrating the derivative
of their boundary flux gives the exact energy identity below. A unit-modulus
Floquet multiplier preserves this flux, so there is no boundary term.

Consequently the derivative-energy integral is at most (R+Q) times the
solution-mass integral when |E|≤R and |V|≤Q. This proves the energy estimate
needed in the IDS/conjugacy argument directly on a period; no external local
solution estimate is used or assumed.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set MeasureTheory

/-- Real and imaginary components of an actual classical Schrödinger
solution, with the first derivatives recorded explicitly. -/
structure RealSchrodingerPair (V : ℝ → ℝ) (E : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  du : ℝ → ℝ
  dv : ℝ → ℝ
  deriv_u : ∀ x, HasDerivAt u (du x) x
  deriv_v : ∀ x, HasDerivAt v (dv x) x
  deriv_du : ∀ x, HasDerivAt du ((V x-E)*u x) x
  deriv_dv : ∀ x, HasDerivAt dv ((V x-E)*v x) x

namespace RealSchrodingerPair

variable {V : ℝ → ℝ} {E : ℝ} (p : RealSchrodingerPair V E)

def mass (x : ℝ) : ℝ := (p.u x)^2+(p.v x)^2
def energy (x : ℝ) : ℝ := (p.du x)^2+(p.dv x)^2
def flux (x : ℝ) : ℝ := p.u x*p.du x+p.v x*p.dv x

theorem mass_nonneg (x : ℝ) : 0 ≤ p.mass x := add_nonneg (sq_nonneg _) (sq_nonneg _)
theorem energy_nonneg (x : ℝ) : 0 ≤ p.energy x := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem continuous_u : Continuous p.u := continuous_iff_continuousAt.mpr
  (fun x => (p.deriv_u x).continuousAt)
theorem continuous_v : Continuous p.v := continuous_iff_continuousAt.mpr
  (fun x => (p.deriv_v x).continuousAt)
theorem continuous_du : Continuous p.du := continuous_iff_continuousAt.mpr
  (fun x => (p.deriv_du x).continuousAt)
theorem continuous_dv : Continuous p.dv := continuous_iff_continuousAt.mpr
  (fun x => (p.deriv_dv x).continuousAt)
theorem continuous_mass : Continuous p.mass := (p.continuous_u.pow 2).add (p.continuous_v.pow 2)
theorem continuous_energy : Continuous p.energy := (p.continuous_du.pow 2).add (p.continuous_dv.pow 2)

theorem hasDerivAt_flux (x : ℝ) :
    HasDerivAt p.flux (p.energy x-(E-V x)*p.mass x) x := by
  have hd := ((p.deriv_u x).mul (p.deriv_du x)).add
    ((p.deriv_v x).mul (p.deriv_dv x))
  change HasDerivAt (p.u*p.du+p.v*p.dv)
    ((p.du x)^2+(p.dv x)^2-(E-V x)*((p.u x)^2+(p.v x)^2)) x
  convert hd using 1
  ring

theorem integral_energy_identity (hV : Continuous V) (T : ℝ) :
    (∫ x in 0..T, p.energy x) =
      (∫ x in 0..T, (E-V x)*p.mass x)+p.flux T-p.flux 0 := by
  have henergy : IntervalIntegrable p.energy volume 0 T :=
    p.continuous_energy.intervalIntegrable (0:ℝ) T
  have hmass : IntervalIntegrable (fun x => (E-V x)*p.mass x) volume 0 T :=
    ((continuous_const.sub hV).mul p.continuous_mass).intervalIntegrable (0:ℝ) T
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => p.hasDerivAt_flux x) (henergy.sub hmass)
  rw [intervalIntegral.integral_sub henergy hmass] at hFTC
  linarith

/-- Multiplication of both Cauchy-data vectors by the same complex unit
preserves their real scalar product, i.e. the boundary flux. -/
theorem flux_eq_of_floquet {T a b : ℝ} (hab : a^2+b^2=1)
    (hu : p.u T=a*p.u 0-b*p.v 0) (hv : p.v T=b*p.u 0+a*p.v 0)
    (hdu : p.du T=a*p.du 0-b*p.dv 0) (hdv : p.dv T=b*p.du 0+a*p.dv 0) :
    p.flux T=p.flux 0 := by
  dsimp [flux]
  rw [hu,hv,hdu,hdv]
  calc
    (a*p.u 0-b*p.v 0)*(a*p.du 0-b*p.dv 0)+
        (b*p.u 0+a*p.v 0)*(b*p.du 0+a*p.dv 0) =
        (a^2+b^2)*(p.u 0*p.du 0+p.v 0*p.dv 0) := by ring
    _ = _ := by rw [hab,one_mul]

theorem floquet_integral_energy_identity (hV : Continuous V) {T a b : ℝ}
    (hab : a^2+b^2=1)
    (hu : p.u T=a*p.u 0-b*p.v 0) (hv : p.v T=b*p.u 0+a*p.v 0)
    (hdu : p.du T=a*p.du 0-b*p.dv 0) (hdv : p.dv T=b*p.du 0+a*p.dv 0) :
    (∫ x in 0..T, p.energy x) = ∫ x in 0..T, (E-V x)*p.mass x := by
  rw [p.integral_energy_identity hV T,p.flux_eq_of_floquet hab hu hv hdu hdv]
  ring

/-- Uniform derivative-energy control follows from the differential equation
and the actual Floquet boundary data. -/
theorem floquet_integral_energy_le (hV : Continuous V) {T a b R Q : ℝ}
    (hT : 0 ≤ T) (hE : |E| ≤ R) (hVbound : ∀ x ∈ Icc 0 T, |V x| ≤ Q)
    (hab : a^2+b^2=1)
    (hu : p.u T=a*p.u 0-b*p.v 0) (hv : p.v T=b*p.u 0+a*p.v 0)
    (hdu : p.du T=a*p.du 0-b*p.dv 0) (hdv : p.dv T=b*p.du 0+a*p.dv 0) :
    (∫ x in 0..T, p.energy x) ≤ (R+Q)*(∫ x in 0..T, p.mass x) := by
  rw [p.floquet_integral_energy_identity hV hab hu hv hdu hdv,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hT
    (((continuous_const.sub hV).mul p.continuous_mass).intervalIntegrable _ _)
    ((continuous_const.mul p.continuous_mass).intervalIntegrable _ _)
  intro x hx
  change (E-V x)*p.mass x ≤ (R+Q)*p.mass x
  have hEx : E ≤ R := (le_abs_self E).trans hE
  have hVx : -Q ≤ V x := (abs_le.mp (hVbound x hx)).1
  exact mul_le_mul_of_nonneg_right (by linarith) (p.mass_nonneg x)

theorem floquet_integral_total_energy_le (hV : Continuous V) {T a b R Q : ℝ}
    (hT : 0 ≤ T) (hE : |E| ≤ R) (hVbound : ∀ x ∈ Icc 0 T, |V x| ≤ Q)
    (hab : a^2+b^2=1)
    (hu : p.u T=a*p.u 0-b*p.v 0) (hv : p.v T=b*p.u 0+a*p.v 0)
    (hdu : p.du T=a*p.du 0-b*p.dv 0) (hdv : p.dv T=b*p.du 0+a*p.dv 0) :
    (∫ x in 0..T, p.mass x+p.energy x) ≤
      (1+R+Q)*(∫ x in 0..T, p.mass x) := by
  rw [intervalIntegral.integral_add (p.continuous_mass.intervalIntegrable _ _)
    (p.continuous_energy.intervalIntegrable _ _)]
  have henergy := p.floquet_integral_energy_le hV hT hE hVbound hab hu hv hdu hdv
  nlinarith

end RealSchrodingerPair

#print axioms RealSchrodingerPair.integral_energy_identity
#print axioms RealSchrodingerPair.flux_eq_of_floquet
#print axioms RealSchrodingerPair.floquet_integral_energy_identity
#print axioms RealSchrodingerPair.floquet_integral_energy_le
#print axioms RealSchrodingerPair.floquet_integral_total_energy_le

end Cantor.ThinSpectrum
