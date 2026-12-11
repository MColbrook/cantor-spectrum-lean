module

public import Cantor.TensorSpectrum.UnitaryTensor
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Scalar spectral measures of the actual tensor evolution

Fourier uniqueness identifies the diagonal measure of an elementary tensor
with the convolution of the two factor diagonal measures. Consequently one
purely absolutely continuous factor makes the constructed tensor generator
purely absolutely continuous. No spectral-measure formula is a hypothesis.
The separate identification with the differential tensor sum is still needed
for the manuscript's Schrödinger operator statement.
-/

@[expose] public section

noncomputable section

namespace Cantor.TensorSpectrum

open TauCeti TauCeti.Semigroups MeasureTheory UniformSpace TensorProduct
open scoped TensorProduct InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The canonical PVM of the actual self-adjoint Stone generator. -/
def stonePVM (U : StronglyContinuousGroup E) (hU : U.IsUnitary) : ProjValMeasure ℝ E :=
  (U.stoneGenerator hU).spectralPVM (U.isSelfAdjoint_stoneGenerator hU)

theorem inner_eq_charFun_stonePVM (U : StronglyContinuousGroup E) (hU : U.IsUnitary)
    (t : ℝ) (x : E) : ⟪x,U t x⟫_ℂ = charFun ((stonePVM U hU).diag x) t := by
  rw [(U.isSelfAdjoint_stoneGenerator hU).inner_apply_eq_integral_exp hU
    (U.complexGenerator_eq_I_smul_stoneGenerator hU)]
  unfold charFun
  apply integral_congr_ae
  filter_upwards [] with s
  congr 1
  rw [Real.inner_apply]
  push_cast
  ring

/-- **The pure-tensor spectral convolution formula.** Both sides are the
canonical spectral measures of constructed self-adjoint operators. -/
theorem tensor_stone_diag_eq_conv (U : StronglyContinuousGroup E)
    (V : StronglyContinuousGroup F) (hU : U.IsUnitary) (hV : V.IsUnitary)
    (x : E) (y : F) :
    (stonePVM (tensorGroup U V hU hV) (isUnitary_tensorGroup U V hU hV)).diag
        ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F)) =
      (stonePVM U hU).diag x ∗ (stonePVM V hV).diag y := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv,← inner_eq_charFun_stonePVM,← inner_eq_charFun_stonePVM,
    ← inner_eq_charFun_stonePVM]
  simp only [tensorGroup_apply,tensorOperator_coe_tmul,Completion.inner_coe,inner_tmul]

/-- Pure absolute continuity propagates from the second factor to the
actual self-adjoint tensor Stone generator. -/
theorem tensor_stone_absolutelyContinuous_of_right (U : StronglyContinuousGroup E)
    (V : StronglyContinuousGroup F) (hU : U.IsUnitary) (hV : V.IsUnitary)
    (hAC : ∀ y, (stonePVM V hV).diag y ≪ volume) :
    ∀ z, (stonePVM (tensorGroup U V hU hV) (isUnitary_tensorGroup U V hU hV)).diag z ≪ volume := by
  apply absolutelyContinuous_of_pure_tensors
  intro x y
  rw [tensor_stone_diag_eq_conv]
  exact Measure.conv_absolutelyContinuous (hAC y)

/-- Pure absolute continuity propagates from the first factor as well. -/
theorem tensor_stone_absolutelyContinuous_of_left (U : StronglyContinuousGroup E)
    (V : StronglyContinuousGroup F) (hU : U.IsUnitary) (hV : V.IsUnitary)
    (hAC : ∀ x, (stonePVM U hU).diag x ≪ volume) :
    ∀ z, (stonePVM (tensorGroup U V hU hV) (isUnitary_tensorGroup U V hU hV)).diag z ≪ volume := by
  apply absolutelyContinuous_of_pure_tensors
  intro x y
  rw [tensor_stone_diag_eq_conv,Measure.conv_comm]
  exact Measure.conv_absolutelyContinuous (hAC x)

#print axioms tensor_stone_diag_eq_conv
#print axioms tensor_stone_absolutelyContinuous_of_right
#print axioms tensor_stone_absolutelyContinuous_of_left

end Cantor.TensorSpectrum
