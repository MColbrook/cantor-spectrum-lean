module

public import Cantor.Operators.IdentityEdgePerturbation

/-! Actual pointwise real potential addition is exactly the bounded
operator perturbation used in the proved local splitting theorem. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] NormedSpace.toModule

local instance periodicPerturbation_complexScalarSpace : NormedSpace ℂ ℂ :=
  InnerProductSpace.toNormedSpace

namespace Cantor.Operators

open TauCeti CircleSobolev

variable {T : ℝ} [Fact (0 < T)]

theorem periodicPotentialOp_add (V W : C(AddCircle T, ℝ)) :
    periodicPotentialOp (V+W) = periodicPotentialOp V + periodicPotentialOp W := by
  have hcont (f : C(AddCircle T, ℂ)) :
      periodicPotentialOp (V+W) (ofContinuousMap T f) =
        (periodicPotentialOp V + periodicPotentialOp W) (ofContinuousMap T f) := by
    simp only [ContinuousLinearMap.add_apply, periodicPotentialOp_ofContinuousMap]
    rw [← map_add]
    congr 1
    ext x
    simp [complexPeriodicPotential, add_mul, Complex.ofReal_add]
  have h := (denseRange_ofContinuousMap T).equalizer
    (periodicPotentialOp (V+W)).continuous
    (periodicPotentialOp V + periodicPotentialOp W).continuous (funext hcont)
  apply ContinuousLinearMap.ext
  intro a
  exact congrFun h a

theorem periodicPotentialOp_real_smul (c : ℝ) (V : C(AddCircle T, ℝ)) :
    periodicPotentialOp (c • V) = (c : ℂ) • periodicPotentialOp V := by
  have hcont (f : C(AddCircle T, ℂ)) :
      periodicPotentialOp (c • V) (ofContinuousMap T f) =
        ((c : ℂ) • periodicPotentialOp V) (ofContinuousMap T f) := by
    simp only [ContinuousLinearMap.smul_apply, periodicPotentialOp_ofContinuousMap]
    rw [← map_smul]
    congr 1
    ext x
    simp [complexPeriodicPotential, Complex.ofReal_mul, mul_assoc]
  have h := (denseRange_ofContinuousMap T).equalizer
    (periodicPotentialOp (c • V)).continuous
    ((c : ℂ) • periodicPotentialOp V).continuous (funext hcont)
  apply ContinuousLinearMap.ext
  intro a
  exact congrFun h a

theorem periodicSchrodinger_add_real_smul (V W : C(AddCircle T, ℝ)) (eps : ℝ) :
    periodicSchrodinger T (V + eps • W) =
      realPerturbedOperator (periodicSchrodinger T V) (periodicPotentialOp W) eps := by
  apply LinearPMap.ext (f := periodicSchrodinger T (V + eps • W))
    (g := realPerturbedOperator (periodicSchrodinger T V) (periodicPotentialOp W) eps) rfl
  intro f hf hg
  change periodicPotentialOp (V + eps • W) f + laplacianRealization ℂ T ⟨f, hf⟩ =
    (eps : ℂ) • periodicPotentialOp W f +
      (periodicPotentialOp V f + laplacianRealization ℂ T ⟨f, hg⟩)
  rw [periodicPotentialOp_add, periodicPotentialOp_real_smul]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  module

end Cantor.Operators

#print axioms Cantor.Operators.periodicPotentialOp_add
#print axioms Cantor.Operators.periodicPotentialOp_real_smul
#print axioms Cantor.Operators.periodicSchrodinger_add_real_smul
