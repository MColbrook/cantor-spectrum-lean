module

public import Cantor.Operators.PickFluxLeft
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Actual normalized nonvanishing Weyl solutions from genuine Riccati data

The solution is the ordinary complex exponential of the actual integral of
the logarithmic derivative. Its two derivative identities, normalization,
nonvanishing and half-line L² conclusions are all proved. No solution or
integrability oracle is part of the input.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory Set

def riccatiWeylSolution (m : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (∫ t in (0:ℝ)..x, m t)

def riccatiWeylDerivative (m : ℝ → ℂ) (x : ℝ) : ℂ :=
  m x*riccatiWeylSolution m x

@[simp] theorem riccatiWeylSolution_zero (m : ℝ → ℂ) : riccatiWeylSolution m 0 = 1 := by
  simp [riccatiWeylSolution]

@[simp] theorem riccatiWeylDerivative_zero (m : ℝ → ℂ) : riccatiWeylDerivative m 0 = m 0 := by
  simp [riccatiWeylDerivative]

theorem riccatiWeylSolution_ne_zero (m : ℝ → ℂ) (x : ℝ) : riccatiWeylSolution m x ≠ 0 :=
  Complex.exp_ne_zero _

theorem hasDerivAt_riccatiWeylSolution {m : ℝ → ℂ} (hm : Continuous m) (x : ℝ) :
    HasDerivAt (riccatiWeylSolution m) (riccatiWeylDerivative m x) x := by
  have h := (hm.integral_hasStrictDerivAt 0 x).hasDerivAt.cexp
  convert h using 1
  · rfl
  · exact mul_comm _ _

theorem hasDerivAt_riccatiWeylDerivative {m : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hm : ∀ x, HasDerivAt m ((q x:ℂ)-z-(m x)^2) x) (x : ℝ) :
    HasDerivAt (riccatiWeylDerivative m) (((q x:ℂ)-z)*riccatiWeylSolution m x) x := by
  have hmc : Continuous m := continuous_iff_continuousAt.mpr fun t => (hm t).continuousAt
  have h := (hm x).mul (hasDerivAt_riccatiWeylSolution hmc x)
  convert h using 1
  · rfl
  · dsimp [riccatiWeylDerivative]
    ring

@[simp] theorem pickFlux_riccatiWeyl_zero (m : ℝ → ℂ) :
    pickFlux (riccatiWeylSolution m) (riccatiWeylDerivative m) 0 = (m 0).im := by
  simp [pickFlux]

/-- Actual right-half-line L² membership and its exact initial-flux bound. -/
theorem riccatiWeylSolution_memLp_right {m : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hm : ∀ x, HasDerivAt m ((q x:ℂ)-z-(m x)^2) x) (hz : 0 < z.im)
    (hIm : ∀ x, 0 ≤ x → 0 ≤ (m x).im) :
    MemLp (riccatiWeylSolution m) 2 (volume.restrict (Ioi 0)) ∧
      (∫ x in Ioi (0:ℝ), ‖riccatiWeylSolution m x‖^2) ≤ (m 0).im/z.im := by
  have hmc : Continuous m := continuous_iff_continuousAt.mpr fun t => (hm t).continuousAt
  simpa only [pickFlux_riccatiWeyl_zero] using memLp_Ioi_of_pick_logarithmic
    (hasDerivAt_riccatiWeylSolution hmc) (hasDerivAt_riccatiWeylDerivative hm) hz
    (fun _ _ => rfl) hIm

/-- Actual left-half-line L² membership and the matching signed flux bound. -/
theorem riccatiWeylSolution_memLp_left {m : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hm : ∀ x, HasDerivAt m ((q x:ℂ)-z-(m x)^2) x) (hz : 0 < z.im)
    (hIm : ∀ x, x ≤ 0 → (m x).im ≤ 0) :
    MemLp (riccatiWeylSolution m) 2 (volume.restrict (Iic 0)) ∧
      (∫ x in Iic (0:ℝ), ‖riccatiWeylSolution m x‖^2) ≤ -(m 0).im/z.im := by
  have hmc : Continuous m := continuous_iff_continuousAt.mpr fun t => (hm t).continuousAt
  simpa only [pickFlux_riccatiWeyl_zero] using memLp_Iic_of_negative_pick_logarithmic
    (hasDerivAt_riccatiWeylSolution hmc) (hasDerivAt_riccatiWeylDerivative hm) hz
    (fun _ _ => rfl) hIm

end Cantor.Operators

#print axioms Cantor.Operators.riccatiWeylSolution_zero
#print axioms Cantor.Operators.riccatiWeylSolution_ne_zero
#print axioms Cantor.Operators.hasDerivAt_riccatiWeylSolution
#print axioms Cantor.Operators.hasDerivAt_riccatiWeylDerivative
#print axioms Cantor.Operators.riccatiWeylSolution_memLp_right
#print axioms Cantor.Operators.riccatiWeylSolution_memLp_left
