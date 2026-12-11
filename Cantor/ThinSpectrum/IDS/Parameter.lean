module

public import TauCeti.Analysis.ODE.DysonSeries.Parameter
public import Mathlib.Tactic.Ring

/-!
# Actual energy variation for the Schrödinger first-order equation

The coefficient is literally [[0,1],[V(t)-E,0]]. Canonical TauCeti's proved
Dyson parameter-variation theorem, applied to the actual Wronskian form,
gives its energy-derivative mass identity. No family of solutions or IDS
identity is supplied as a hypothesis. Authors of the reused proof: the
Tau Ceti contributors, Apache-2.0, pinned canonical revision.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum.IDS

open TauCeti MeasureTheory

abbrev PhaseSpace := ℝ×ℝ

def freeCoefficient : PhaseSpace →L[ℝ] PhaseSpace :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : PhaseSpace →L[ℝ] ℝ)

def positionCoefficient : PhaseSpace →L[ℝ] PhaseSpace :=
  (0 : PhaseSpace →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

def coefficient (V : ℝ → ℝ) (E t : ℝ) : PhaseSpace →L[ℝ] PhaseSpace :=
  freeCoefficient + (V t-E) • positionCoefficient

def energyDerivative : PhaseSpace →L[ℝ] PhaseSpace := -positionCoefficient

def wronskianForm : PhaseSpace →L[ℝ] PhaseSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)

@[simp] theorem coefficient_apply (V : ℝ → ℝ) (E t : ℝ) (v : PhaseSpace) :
    coefficient V E t v = (v.2,(V t-E)*v.1) := by
  simp [coefficient,freeCoefficient,positionCoefficient]

@[simp] theorem energyDerivative_apply (v : PhaseSpace) : energyDerivative v = (0,-v.1) := by
  simp [energyDerivative,positionCoefficient]

@[simp] theorem wronskianForm_apply (u v : PhaseSpace) :
    wronskianForm u v = u.1*v.2-u.2*v.1 := by
  simp [wronskianForm,smul_eq_mul]

theorem continuous_coefficient {V : ℝ → ℝ} (hV : Continuous V) :
    Continuous (Function.uncurry (coefficient V)) := by
  change Continuous (fun p : ℝ×ℝ => freeCoefficient+(V p.2-p.1) • positionCoefficient)
  exact continuous_const.add (((hV.comp continuous_snd).sub continuous_fst).smul continuous_const)

theorem hasDerivAt_coefficient (V : ℝ → ℝ) (E t : ℝ) :
    HasDerivAt (fun e => coefficient V e t) energyDerivative E := by
  have h := (((hasDerivAt_const E (V t)).sub (hasDerivAt_id E)).smul_const positionCoefficient).const_add
    freeCoefficient
  simpa only [coefficient,energyDerivative,zero_sub,neg_one_smul,Pi.sub_apply,id_eq] using! h

theorem coefficient_skew (V : ℝ → ℝ) (E t : ℝ) (u v : PhaseSpace) :
    wronskianForm (coefficient V E t u) v + wronskianForm u (coefficient V E t v) = 0 := by
  simp only [wronskianForm_apply,coefficient_apply]
  ring

/-- The actual canonical first-order propagator, not an abstract transfer
matrix with an assumed relation to the Schrödinger equation. -/
def firstOrderFlow (V : ℝ → ℝ) (E t : ℝ) : PhaseSpace →L[ℝ] PhaseSpace :=
  dysonSeriesLeft (coefficient V E) t

theorem differentiableAt_firstOrderFlow_energy {V : ℝ → ℝ} (hV : Continuous V) (E T : ℝ) :
    DifferentiableAt ℝ (fun e => firstOrderFlow V e T) E := by
  exact (hasDerivAt_dysonSeriesLeft_parameter
    (p := coefficient V) (p' := fun (_ : ℝ) (_ : ℝ) => energyDerivative)
    (continuous_coefficient hV) (continuous_const : Continuous (fun _ : ℝ×ℝ => energyDerivative))
    (hasDerivAt_coefficient V) E T).differentiableAt

theorem wronskian_energy_variation {V : ℝ → ℝ} (hV : Continuous V) (E T : ℝ)
    (u v : PhaseSpace) :
    wronskianForm (firstOrderFlow V E T u) (deriv (fun e => firstOrderFlow V e T) E v) =
      -(∫ t in 0..T, (firstOrderFlow V E t u).1*(firstOrderFlow V E t v).1) := by
  have h := apply_dysonSeriesLeft_apply_deriv_dysonSeriesLeft_apply_eq_integral
    (S := coefficient V) (S' := fun (_ : ℝ) (_ : ℝ) => energyDerivative)
    (continuous_coefficient hV) (continuous_const : Continuous (fun _ : ℝ×ℝ => energyDerivative))
    (hasDerivAt_coefficient V) wronskianForm (coefficient_skew V E) u v (t := T)
  simpa only [firstOrderFlow,wronskianForm_apply,energyDerivative_apply,
    mul_zero,sub_zero,mul_neg,intervalIntegral.integral_neg] using h

#print axioms wronskian_energy_variation
#print axioms differentiableAt_firstOrderFlow_energy

end Cantor.ThinSpectrum.IDS
