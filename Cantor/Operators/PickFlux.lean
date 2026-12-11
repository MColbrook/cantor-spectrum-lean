module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Actual half-line L² control from the complex Schrödinger Pick flux

For ψ″=(q-z)ψ with real q and Im z>0, the genuine flux
Im(ψ′ conjugate ψ) has derivative -Im z |ψ|². Nonnegative right-hand flux
therefore bounds the actual half-line integral and proves L² membership.
The final corollary obtains its sign from the genuine logarithmic-derivative
equation ψ′=mψ and Im m≥0. No inverse-spectral existence is assumed.

Mathlib reuse: real differentiation of complex products, actual FTC,
bounded interval-integral criterion for half-line integrability, and the
proved L²/squared-norm integrability equivalence, Apache-2.0.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory Set Filter
open scoped Topology ENNReal

def pickFlux (psi dpsi : ℝ → ℂ) (x : ℝ) : ℝ :=
  (dpsi x * star (psi x)).im

theorem hasDerivAt_pickFlux {psi dpsi : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hpsi : ∀ x, HasDerivAt psi (dpsi x) x)
    (hdpsi : ∀ x, HasDerivAt dpsi (((q x:ℂ)-z)*psi x) x) (x : ℝ) :
    HasDerivAt (pickFlux psi dpsi) (-z.im * ‖psi x‖^2) x := by
  have hp := (hdpsi x).mul (hpsi x).star
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hp
  convert h using 1
  · rfl
  · change -z.im * ‖psi x‖^2 =
      (((q x:ℂ)-z)*psi x*star (psi x)+dpsi x*star (dpsi x)).im
    simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring

theorem pickFlux_interval_identity {psi dpsi : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hpsi : ∀ x, HasDerivAt psi (dpsi x) x)
    (hdpsi : ∀ x, HasDerivAt dpsi (((q x:ℂ)-z)*psi x) x) (a b : ℝ) :
    -z.im * (∫ x in a..b, ‖psi x‖^2) = pickFlux psi dpsi b-pickFlux psi dpsi a := by
  have hc : Continuous psi := continuous_iff_continuousAt.mpr fun x => (hpsi x).continuousAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_pickFlux hpsi hdpsi x)
    (((hc.norm.pow 2).const_mul (-z.im)).intervalIntegrable a b)
  simpa only [intervalIntegral.integral_const_mul] using hFTC

theorem integral_norm_sq_le_pickFlux {psi dpsi : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hpsi : ∀ x, HasDerivAt psi (dpsi x) x)
    (hdpsi : ∀ x, HasDerivAt dpsi (((q x:ℂ)-z)*psi x) x)
    (hz : 0 < z.im) (hflux : ∀ x, 0 ≤ x → 0 ≤ pickFlux psi dpsi x)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in (0:ℝ)..R, ‖psi x‖^2) ≤ pickFlux psi dpsi 0/z.im := by
  have h := pickFlux_interval_identity hpsi hdpsi 0 R
  have hpos := hflux R hR
  apply (le_div_iff₀ hz).mpr
  nlinarith

theorem integrableOn_norm_sq_Ioi_of_pickFlux {psi dpsi : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hpsi : ∀ x, HasDerivAt psi (dpsi x) x)
    (hdpsi : ∀ x, HasDerivAt dpsi (((q x:ℂ)-z)*psi x) x)
    (hz : 0 < z.im) (hflux : ∀ x, 0 ≤ x → 0 ≤ pickFlux psi dpsi x) :
    IntegrableOn (fun x => ‖psi x‖^2) (Ioi 0) := by
  have hc : Continuous psi := continuous_iff_continuousAt.mpr fun x => (hpsi x).continuousAt
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded
    (b := fun n : ℕ => (n:ℝ)) (pickFlux psi dpsi 0/z.im) 0
    (fun n => (hc.norm.pow 2).integrableOn_Ioc) tendsto_natCast_atTop_atTop
  apply Eventually.of_forall
  intro n
  have heq : (fun x : ℝ => ‖‖psi x‖^2‖) = fun x => ‖psi x‖^2 :=
    funext fun x => Real.norm_of_nonneg (sq_nonneg _)
  change (∫ x in (0:ℝ)..(n:ℝ), ‖‖psi x‖^2‖) ≤ pickFlux psi dpsi 0/z.im
  rw [heq]
  exact integral_norm_sq_le_pickFlux hpsi hdpsi hz hflux (Nat.cast_nonneg n)

theorem integral_Ioi_norm_sq_le_pickFlux {psi dpsi : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hpsi : ∀ x, HasDerivAt psi (dpsi x) x)
    (hdpsi : ∀ x, HasDerivAt dpsi (((q x:ℂ)-z)*psi x) x)
    (hz : 0 < z.im) (hflux : ∀ x, 0 ≤ x → 0 ≤ pickFlux psi dpsi x) :
    (∫ x in Ioi (0:ℝ), ‖psi x‖^2) ≤ pickFlux psi dpsi 0/z.im := by
  have hint := integrableOn_norm_sq_Ioi_of_pickFlux hpsi hdpsi hz hflux
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hint
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  exact le_of_tendsto hlim (Eventually.of_forall fun n =>
    integral_norm_sq_le_pickFlux hpsi hdpsi hz hflux (Nat.cast_nonneg n))

theorem memLp_Ioi_of_pickFlux {psi dpsi : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hpsi : ∀ x, HasDerivAt psi (dpsi x) x)
    (hdpsi : ∀ x, HasDerivAt dpsi (((q x:ℂ)-z)*psi x) x)
    (hz : 0 < z.im) (hflux : ∀ x, 0 ≤ x → 0 ≤ pickFlux psi dpsi x) :
    MemLp psi 2 (volume.restrict (Ioi 0)) := by
  have hc : Continuous psi := continuous_iff_continuousAt.mpr fun x => (hpsi x).continuousAt
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    (integrableOn_norm_sq_Ioi_of_pickFlux hpsi hdpsi hz hflux)

theorem pickFlux_eq_logarithmic {psi dpsi m : ℝ → ℂ} {x : ℝ}
    (hlog : dpsi x = m x*psi x) :
    pickFlux psi dpsi x = (m x).im*‖psi x‖^2 := by
  rw [pickFlux,hlog]
  simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem memLp_Ioi_of_pick_logarithmic {psi dpsi m : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hpsi : ∀ x, HasDerivAt psi (dpsi x) x)
    (hdpsi : ∀ x, HasDerivAt dpsi (((q x:ℂ)-z)*psi x) x)
    (hz : 0 < z.im) (hlog : ∀ x, 0 ≤ x → dpsi x=m x*psi x)
    (hm : ∀ x, 0 ≤ x → 0 ≤ (m x).im) :
    MemLp psi 2 (volume.restrict (Ioi 0)) ∧
      (∫ x in Ioi (0:ℝ), ‖psi x‖^2) ≤ pickFlux psi dpsi 0/z.im := by
  have hflux (x : ℝ) (hx : 0 ≤ x) : 0 ≤ pickFlux psi dpsi x := by
    rw [pickFlux_eq_logarithmic (hlog x hx)]
    exact mul_nonneg (hm x hx) (sq_nonneg _)
  exact ⟨memLp_Ioi_of_pickFlux hpsi hdpsi hz hflux,
    integral_Ioi_norm_sq_le_pickFlux hpsi hdpsi hz hflux⟩

end Cantor.Operators

#print axioms Cantor.Operators.hasDerivAt_pickFlux
#print axioms Cantor.Operators.pickFlux_interval_identity
#print axioms Cantor.Operators.integral_Ioi_norm_sq_le_pickFlux
#print axioms Cantor.Operators.memLp_Ioi_of_pickFlux
#print axioms Cantor.Operators.memLp_Ioi_of_pick_logarithmic
