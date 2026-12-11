module

public import Cantor.TensorSpectrum.DenseAC
public import TauCeti.Analysis.Semigroups.Group.Unitary
public import TauCeti.Analysis.Normed.Operator.Dense

/-!
# The actual unitary tensor evolution

The tensor action is constructed on the completed Hilbert tensor product.
Strong continuity follows from its values on elementary tensors and a uniform
operator bound. Its self-adjoint Stone generator is therefore constructed,
rather than postulated. Identification with the closed differential tensor
sum and the spectral convolution formula are separate subsequent obligations.
-/

@[expose] public section

noncomputable section

namespace Cantor.TensorSpectrum

open TauCeti.Semigroups UniformSpace TensorProduct
open scoped TensorProduct InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def unitaryOperator (U : StronglyContinuousGroup E) (hU : U.IsUnitary) (t : ℝ) : E →L[ℂ] E :=
  U.complexLinearOperator hU.isComplexLinear t

@[simp] theorem unitaryOperator_apply (U : StronglyContinuousGroup E) (hU : U.IsUnitary)
    (t : ℝ) (x : E) : unitaryOperator U hU t x = U t x :=
  U.complexLinearOperator_apply hU.isComplexLinear t x

theorem norm_unitaryOperator_le_one (U : StronglyContinuousGroup E) (hU : U.IsUnitary) (t : ℝ) :
    ‖unitaryOperator U hU t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simp only [unitaryOperator_apply, hU.norm_map, one_mul, le_refl]

def tensorOperator (U : StronglyContinuousGroup E) (V : StronglyContinuousGroup F)
    (hU : U.IsUnitary) (hV : V.IsUnitary) (t : ℝ) :
    Completion (E ⊗[ℂ] F) →L[ℂ] Completion (E ⊗[ℂ] F) :=
  mapLCompletion (unitaryOperator U hU t) (unitaryOperator V hV t)

theorem norm_tensorOperator_le_one (U : StronglyContinuousGroup E) (V : StronglyContinuousGroup F)
    (hU : U.IsUnitary) (hV : V.IsUnitary) (t : ℝ) : ‖tensorOperator U V hU hV t‖ ≤ 1 := by
  exact (norm_mapLCompletion_le _ _).trans (by
    simpa only [one_mul] using mul_le_mul (norm_unitaryOperator_le_one U hU t)
      (norm_unitaryOperator_le_one V hV t) (norm_nonneg _) zero_le_one)

@[simp] theorem tensorOperator_coe_tmul (U : StronglyContinuousGroup E)
    (V : StronglyContinuousGroup F) (hU : U.IsUnitary) (hV : V.IsUnitary)
    (t : ℝ) (x : E) (y : F) :
    tensorOperator U V hU hV t (x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) =
      (U t x ⊗ₜ[ℂ] V t y : E ⊗[ℂ] F) := by
  simpa only [tensorOperator,unitaryOperator_apply] using
    mapLCompletion_tmul (unitaryOperator U hU t) (unitaryOperator V hV t) x y

theorem continuous_tensorOperator_apply (U : StronglyContinuousGroup E)
    (V : StronglyContinuousGroup F) (hU : U.IsUnitary) (hV : V.IsUnitary)
    (z : Completion (E ⊗[ℂ] F)) : Continuous fun t => tensorOperator U V hU hV t z := by
  apply ContinuousLinearMap.continuous_apply_of_dense_span
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (dense_span_coe_tmul ℂ E F))
    (norm_tensorOperator_le_one U V hU hV)
  rintro _ ⟨⟨x,y⟩,rfl⟩
  have hc := (((Completion.continuous_coe (E ⊗[ℂ] F)).comp continuous_tmul).comp
    ((U.continuous_orbit x).prodMk (V.continuous_orbit y)))
  exact hc.congr fun t => (tensorOperator_coe_tmul U V hU hV t x y).symm

def tensorGroup (U : StronglyContinuousGroup E) (V : StronglyContinuousGroup F)
    (hU : U.IsUnitary) (hV : V.IsUnitary) : StronglyContinuousGroup (Completion (E ⊗[ℂ] F)) where
  toFun t := (tensorOperator U V hU hV t).restrictScalars ℝ
  map_zero' := by
    ext z
    change tensorOperator U V hU hV 0 z = z
    simp [tensorOperator,unitaryOperator,mapLCompletion_id]
  map_add' s t := by
    ext z
    change tensorOperator U V hU hV (s+t) z =
      tensorOperator U V hU hV s (tensorOperator U V hU hV t z)
    simp only [tensorOperator,unitaryOperator,StronglyContinuousGroup.complexLinearOperator_add,
      mapLCompletion_comp,ContinuousLinearMap.comp_apply]
  continuousAt_zero' z := (continuous_tensorOperator_apply U V hU hV z).continuousAt

@[simp] theorem tensorGroup_apply (U : StronglyContinuousGroup E)
    (V : StronglyContinuousGroup F) (hU : U.IsUnitary) (hV : V.IsUnitary)
    (t : ℝ) (z : Completion (E ⊗[ℂ] F)) :
    tensorGroup U V hU hV t z = tensorOperator U V hU hV t z := rfl

theorem isUnitary_tensorGroup (U : StronglyContinuousGroup E)
    (V : StronglyContinuousGroup F) (hU : U.IsUnitary) (hV : V.IsUnitary) :
    (tensorGroup U V hU hV).IsUnitary := by
  apply StronglyContinuousGroup.isUnitary_of_isComplexLinear_of_opNorm_le_one
  · apply ((tensorGroup U V hU hV).toSemigroup.isComplexLinear_iff).mpr
    intro t c z
    simp only [StronglyContinuousGroup.toSemigroup_apply,tensorGroup_apply]
    exact (tensorOperator U V hU hV (t:ℝ)).map_smul c z
  · intro t
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖tensorOperator U V hU hV t z‖ ≤ 1 * ‖z‖
    exact (tensorOperator U V hU hV t).le_of_opNorm_le
      (norm_tensorOperator_le_one U V hU hV t) z

/-- The actual self-adjoint Stone generator of the tensor evolution. -/
def tensorGenerator (U : StronglyContinuousGroup E) (V : StronglyContinuousGroup F)
    (hU : U.IsUnitary) (hV : V.IsUnitary) :
    Completion (E ⊗[ℂ] F) →ₗ.[ℂ] Completion (E ⊗[ℂ] F) :=
  (tensorGroup U V hU hV).stoneGenerator (isUnitary_tensorGroup U V hU hV)

theorem isSelfAdjoint_tensorGenerator (U : StronglyContinuousGroup E)
    (V : StronglyContinuousGroup F) (hU : U.IsUnitary) (hV : V.IsUnitary) :
    IsSelfAdjoint (tensorGenerator U V hU hV) :=
  StronglyContinuousGroup.isSelfAdjoint_stoneGenerator _ _

#print axioms continuous_tensorOperator_apply
#print axioms isUnitary_tensorGroup
#print axioms isSelfAdjoint_tensorGenerator

end Cantor.TensorSpectrum
