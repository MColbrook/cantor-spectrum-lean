module

public import Cantor.Operators.PeriodicHill

/-! A classical periodic Hill solution lies in the actual periodic H² domain,
with its original continuous representative and exact differential action. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

local instance periodicHillDomain_complexScalarSpace : NormedSpace ℂ ℂ :=
  InnerProductSpace.toNormedSpace

namespace Cantor.Operators

open TauCeti CircleSobolev

variable {T : ℝ} [Fact (0 < T)]

theorem periodicH2_of_hillSolution (V : C(AddCircle T, ℝ)) (energy : ℝ)
    (w : ℝ → ℂ) (hw : IsHillSolution (fun x : ℝ => -V x) (energy : ℂ) w)
    (hper : Function.Periodic w T) :
    ∃ a : CircleSobolev 2 ℂ,
      (∀ x : ℝ, periodicH2Value (T := T) a x = w x) ∧
      periodicH2SchrodingerAction V a = (energy : ℂ) • inclusion zero_le_two a := by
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
  obtain ⟨a, haF, _haG, haH⟩ := exists_periodicH2_of_classical_derivatives F G H hdF hdG
  refine ⟨a, fun x => (congrArg (fun f : C(AddCircle T, ℂ) => f x) haF).trans (hF x), ?_⟩
  change laplacian T (by norm_num : (0 : ℝ) + 2 ≤ 2) a +
    periodicPotentialOp V (inclusion zero_le_two a) =
      (energy : ℂ) • inclusion zero_le_two a
  rw [haH, ← periodicH2Value_class (T := T) a, haF,
    periodicPotentialOp_ofContinuousMap, ← map_neg, ← map_add, ← map_smul]
  congr 1
  dsimp [H]
  abel

end Cantor.Operators

#print axioms Cantor.Operators.periodicH2_of_hillSolution
