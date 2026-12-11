module

public import Cantor.Operators.PeriodicSpectrum
public import TauCeti.Analysis.ODE.Hill
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Actual periodic operator spectrum and classical Hill solutions

Spectral membership is equivalent to existence of a nonzero actual classical
periodic solution of u''=(V−energy)u. Both directions pass through the exact
proved H² domain; no Floquet or eigenfunction regularity oracle is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

local instance periodicHill_complexScalarSpace : NormedSpace ℂ ℂ :=
  InnerProductSpace.toNormedSpace

namespace Cantor.Operators

open TauCeti CircleSobolev

variable {T : ℝ} [Fact (0 < T)]

theorem periodicH2_eigenfunction_isHillSolution (V : C(AddCircle T, ℝ))
    (energy : ℝ) (a : CircleSobolev 2 ℂ)
    (ha : periodicH2SchrodingerAction V a = (energy : ℂ) • inclusion zero_le_two a) :
    IsHillSolution (fun x : ℝ => -V x) (energy : ℂ)
      (fun x : ℝ => periodicH2Value (T := T) a x) := by
  let F : ℝ → ℂ := fun x => periodicH2Value (T := T) a x
  let G : ℝ → ℂ := fun x => periodicH2FirstDerivative (T := T) a x
  let H : ℝ → ℂ := fun x => ((V x : ℂ) - (energy : ℂ)) * F x
  have hF (x : ℝ) : HasDerivAt F (G x) x := periodicH2Value_hasDerivAt a x
  have hG (x : ℝ) : HasDerivAt G (H x) x :=
    periodicH2_eigenfunction_classical V energy a ha x
  have hdF : deriv F = G := funext fun x => (hF x).deriv
  have hdG : deriv G = H := funext fun x => (hG x).deriv
  have hH : Continuous H :=
    (((Complex.continuous_ofReal.comp V.continuous).comp (AddCircle.continuous_mk' T)).sub
      continuous_const).mul
      ((periodicH2Value (T := T) a).continuous.comp (AddCircle.continuous_mk' T))
  have hG1 : ContDiff ℝ 1 G := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hG x).differentiableAt, by rwa [hdG]⟩
  have hF2 : ContDiff ℝ 2 F := by
    change ContDiff ℝ (1 + 1) F
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun x => (hF x).differentiableAt, by simp, ?_⟩
    rwa [hdF]
  apply isHillSolution_iff.mpr
  refine ⟨hF2, fun x => ?_⟩
  change deriv (deriv F) x + ((energy : ℂ) + ((-V x : ℝ) : ℂ)) * F x = 0
  rw [hdF, hdG]
  dsimp [H]
  push_cast
  ring

theorem periodicH2Value_lift_ne_zero (a : CircleSobolev 2 ℂ) (ha : a ≠ 0) :
    (fun x : ℝ => periodicH2Value (T := T) a x) ≠ 0 := by
  intro h
  apply ha
  apply (toContinuousMap_injective T (by norm_num : (1 : ℝ) / 2 < 2))
  rw [map_zero]
  change periodicH2Value (T := T) a = 0
  ext x
  refine Quotient.inductionOn x fun y => ?_
  have hy := congrFun h y
  simpa only [Pi.zero_apply, ContinuousMap.zero_apply] using hy

/-- The actual periodic operator spectrum agrees with existence of an actual
nonzero periodic solution of the classical continuum equation. -/
theorem periodicSchrodingerSpectrum_iff_hillSolution (V : C(AddCircle T, ℝ))
    (energy : ℝ) :
    energy ∈ periodicSchrodingerSpectrum T V ↔
      ∃ w : ℝ → ℂ, IsHillSolution (fun x : ℝ => -V x) (energy : ℂ) w ∧
        w ≠ 0 ∧ Function.Periodic w T := by
  rw [periodicSchrodingerSpectrum_iff_eigenfunction]
  constructor
  · rintro ⟨a, ha0, hae⟩
    refine ⟨fun x : ℝ => periodicH2Value (T := T) a x,
      periodicH2_eigenfunction_isHillSolution V energy a hae,
      periodicH2Value_lift_ne_zero a ha0, ?_⟩
    intro x
    simp
  · rintro ⟨w, hw, hw0, hper⟩
    have hperG : Function.Periodic (deriv w) T := by
      intro x
      have hf : (fun y : ℝ => w (y + T)) = w := funext hper
      have h := congrArg (fun f : ℝ → ℂ => deriv f x) hf
      simpa only [deriv_comp_add_const] using h
    let F : C(AddCircle T, ℂ) := ⟨hper.lift, continuous_coinduced_dom.2 hw.continuous⟩
    let G : C(AddCircle T, ℂ) := ⟨hperG.lift, continuous_coinduced_dom.2 hw.continuous_deriv⟩
    let H : C(AddCircle T, ℂ) := complexPeriodicPotential V * F - (energy : ℂ) • F
    have hF (x : ℝ) : F x = w x := hper.lift_coe x
    have hG (x : ℝ) : G x = deriv w x := hperG.lift_coe x
    have hFF : (fun x : ℝ => F x) = w := funext hF
    have hGG : (fun x : ℝ => G x) = deriv w := funext hG
    have hdF (x : ℝ) : HasDerivAt (fun y : ℝ => F y) (G x) x := by
      rw [hFF, hG]
      exact hw.hasDerivAt x
    have hdG (x : ℝ) : HasDerivAt (fun y : ℝ => G y) (H x) x := by
      rw [hGG]
      apply (hw.hasDerivAt_deriv x).congr_deriv
      simp only [H, complexPeriodicPotential, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
        ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul, hF]
      push_cast
      ring
    obtain ⟨a, haF, haG, haH⟩ := exists_periodicH2_of_classical_derivatives F G H hdF hdG
    have hF0 : F ≠ 0 := by
      intro h
      apply hw0
      funext x
      rw [← hF x, h]
      rfl
    refine ⟨a, ?_, ?_⟩
    · intro ha
      apply hF0
      rw [← haF, ha]
      simp [periodicH2Value]
    · change laplacian T (by norm_num : (0 : ℝ) + 2 ≤ 2) a +
        periodicPotentialOp V (inclusion zero_le_two a) =
          (energy : ℂ) • inclusion zero_le_two a
      rw [haH, ← periodicH2Value_class (T := T) a, haF,
        periodicPotentialOp_ofContinuousMap, ← map_neg, ← map_add, ← map_smul]
      congr 1
      dsimp [H]
      abel

end Cantor.Operators

#print axioms Cantor.Operators.periodicH2_eigenfunction_isHillSolution
#print axioms Cantor.Operators.periodicSchrodingerSpectrum_iff_hillSolution
