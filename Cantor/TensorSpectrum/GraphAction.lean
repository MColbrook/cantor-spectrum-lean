module

public import Cantor.TensorSpectrum.SumSpectrum
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Actual action of the tensor generator on domain tensors -/

public section

namespace Cantor.TensorSpectrum

open TauCeti.Semigroups UniformSpace TensorProduct
open scoped Topology TensorProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem hasDerivAt_stone_orbit (U : StronglyContinuousGroup E) (hU : U.IsUnitary)
    (x : (U.stoneGenerator hU).domain) :
    HasDerivAt (fun t : ℝ => U t (x:E)) (Complex.I • U.stoneGenerator hU x) 0 := by
  have hxc : (x:E) ∈ (U.complexGenerator hU).domain := by
    rw [U.complexGenerator_domain]
    exact (U.stoneGenerator_domain hU) ▸ x.property
  have hxU := (U.mem_complexGenerator_domain_iff hU (x:E)).mp hxc
  have hd : HasDerivAt (fun t : ℝ => U t (x:E))
      (U.complexGenerator hU ⟨(x:E),hxc⟩) 0 := by
    simpa only [U.complexGenerator_apply] using U.hasDerivAt_zero ⟨(x:E),hxU⟩
  have hxsm : (x:E) ∈ (Complex.I • U.stoneGenerator hU).domain := by
    simpa only [LinearPMap.smul_domain] using x.property
  have heq : U.complexGenerator hU ⟨(x:E),hxc⟩ = Complex.I • U.stoneGenerator hU x := by
    calc
      _ = (Complex.I • U.stoneGenerator hU) ⟨(x:E),hxsm⟩ :=
        LinearPMap.congr_fun (U.complexGenerator_eq_I_smul_stoneGenerator hU) hxc hxsm
      _ = Complex.I • U.stoneGenerator hU x := LinearPMap.smul_apply _ _ _
  rwa [heq] at hd

/-- Differentiability of an actual orbit gives a graph vector of the actual
Stone generator, with its complete canonical domain. -/
theorem mem_graph_stone_of_hasDerivAt (U : StronglyContinuousGroup E) (hU : U.IsUnitary)
    {x y : E} (hd : HasDerivAt (fun t : ℝ => U t x) (Complex.I • y) 0) :
    (x,y) ∈ (U.stoneGenerator hU).graph := by
  have hxU := U.mem_domain_of_hasDerivAt_zero hd
  have hxc := (U.mem_complexGenerator_domain_iff hU x).mpr hxU
  have hxs : x ∈ (U.stoneGenerator hU).domain := by
    rw [U.stoneGenerator_domain,← U.complexGenerator_domain]
    exact hxc
  have hval : U.complexGenerator hU ⟨x,hxc⟩ = Complex.I • y := by
    rw [U.complexGenerator_apply]
    exact U.generator_eq_of_hasDerivAt_zero hd
  have hstone : U.stoneGenerator hU ⟨x,hxs⟩ = y := by
    rw [U.stoneGenerator_apply,hval,smul_smul]
    simp only [neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  simpa only [hstone] using (U.stoneGenerator hU).mem_graph ⟨x,hxs⟩

theorem hasDerivAt_tensor_orbit (U : StronglyContinuousGroup E) (V : StronglyContinuousGroup F)
    (hU : U.IsUnitary) (hV : V.IsUnitary)
    (x : (U.stoneGenerator hU).domain) (y : (V.stoneGenerator hV).domain) :
    HasDerivAt (fun t : ℝ => tensorGroup U V hU hV t
      ((x:E) ⊗ₜ[ℂ] (y:F) : E ⊗[ℂ] F))
      (Complex.I • (((U.stoneGenerator hU x ⊗ₜ[ℂ] (y:F) : E ⊗[ℂ] F) :
          Completion (E ⊗[ℂ] F)) +
        (((x:E) ⊗ₜ[ℂ] V.stoneGenerator hV y : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F)))) 0 := by
  let B : E →L[ℝ] F →L[ℝ] Completion (E ⊗[ℂ] F) :=
    (tmulCLM ℂ E F).bilinearRestrictScalars ℝ
  have hd := B.hasDerivAt_of_bilinear
    (fun _ => hasDerivAt_stone_orbit U hU x) (fun _ => hasDerivAt_stone_orbit V hV y)
  simpa only [B,ContinuousLinearMap.bilinearRestrictScalars_apply_apply,tmulCLM_apply,
    tensorGroup_apply,tensorOperator_coe_tmul,U.map_zero_apply,V.map_zero_apply,
    tmul_smul,← smul_tmul',Completion.coe_smul,smul_add,add_comm] using hd

/-- On every actual domain elementary tensor, the tensor generator acts by
`A x ⊗ y + x ⊗ B y`. Domain membership is proved from differentiable orbits. -/
theorem domain_tensor_mem_graph (U : StronglyContinuousGroup E) (V : StronglyContinuousGroup F)
    (hU : U.IsUnitary) (hV : V.IsUnitary)
    (x : (U.stoneGenerator hU).domain) (y : (V.stoneGenerator hV).domain) :
    (((((x:E) ⊗ₜ[ℂ] (y:F) : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F))),
      (((U.stoneGenerator hU x ⊗ₜ[ℂ] (y:F) : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F)) +
       (((x:E) ⊗ₜ[ℂ] V.stoneGenerator hV y : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F)))) ∈
      (tensorGenerator U V hU hV).graph :=
  mem_graph_stone_of_hasDerivAt _ (isUnitary_tensorGroup U V hU hV)
    (hasDerivAt_tensor_orbit U V hU hV x y)

#print axioms domain_tensor_mem_graph

end Cantor.TensorSpectrum
