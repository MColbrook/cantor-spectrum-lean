module

public import Cantor.TensorSpectrum.JointCuts

/-! # The standard algebraic tensor graph and its closure -/

@[expose] public section

noncomputable section

namespace Cantor.TensorSpectrum

open TauCeti.Semigroups UniformSpace TensorProduct Filter Set
open scoped Topology TensorProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The linear span of the ordinary algebraic tensor-sum graph vectors.
No spectral or differential identity is built into this definition. -/
def algebraicTensorGraph (U : StronglyContinuousGroup E) (V : StronglyContinuousGroup F)
    (hU : U.IsUnitary) (hV : V.IsUnitary) :
    Submodule ℂ (Completion (E ⊗[ℂ] F) × Completion (E ⊗[ℂ] F)) :=
  Submodule.span ℂ (range fun p : (U.stoneGenerator hU).domain × (V.stoneGenerator hV).domain =>
    (((((p.1:E) ⊗ₜ[ℂ] (p.2:F) : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F))),
      (((U.stoneGenerator hU p.1 ⊗ₜ[ℂ] (p.2:F) : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F)) +
        ((((p.1:E) ⊗ₜ[ℂ] V.stoneGenerator hV p.2 : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F))))))

theorem algebraicTensorGraph_le (U : StronglyContinuousGroup E) (V : StronglyContinuousGroup F)
    (hU : U.IsUnitary) (hV : V.IsUnitary) :
    algebraicTensorGraph U V hU hV ≤ (tensorGenerator U V hU hV).graph := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,y⟩,rfl⟩
  exact domain_tensor_mem_graph U V hU hV x y

theorem closure_algebraicTensorGraph_le (U : StronglyContinuousGroup E)
    (V : StronglyContinuousGroup F) (hU : U.IsUnitary) (hV : V.IsUnitary) :
    (algebraicTensorGraph U V hU hV).topologicalClosure ≤ (tensorGenerator U V hU hV).graph :=
  (algebraicTensorGraph U V hU hV).topologicalClosure_minimal
    (algebraicTensorGraph_le U V hU hV) (isSelfAdjoint_tensorGenerator U V hU hV).isClosed

def jointCutAction (U : StronglyContinuousGroup E) (V : StronglyContinuousGroup F)
    (hU : U.IsUnitary) (hV : V.IsUnitary) (M : ℝ) :
    Completion (E ⊗[ℂ] F) →L[ℂ] Completion (E ⊗[ℂ] F) :=
  mapLCompletion (spectralCutAction U hU M) (spectralCut V hV M) +
    mapLCompletion (spectralCut U hU M) (spectralCutAction V hV M)

def jointCutGraphMap (U : StronglyContinuousGroup E) (V : StronglyContinuousGroup F)
    (hU : U.IsUnitary) (hV : V.IsUnitary) (M : ℝ) :
    Completion (E ⊗[ℂ] F) →L[ℂ] Completion (E ⊗[ℂ] F) × Completion (E ⊗[ℂ] F) :=
  (jointCut U V hU hV M).prod (jointCutAction U V hU hV M)

theorem jointCutGraphMap_mem_closure (U : StronglyContinuousGroup E)
    (V : StronglyContinuousGroup F) (hU : U.IsUnitary) (hV : V.IsUnitary) (M : ℝ)
    (z : Completion (E ⊗[ℂ] F)) :
    jointCutGraphMap U V hU hV M z ∈ (algebraicTensorGraph U V hU hV).topologicalClosure := by
  apply TensorProduct.apply_mem_of_forall_apply_coe_tmul_mem
    (algebraicTensorGraph U V hU hV).isClosed_topologicalClosure
  intro x y
  have hxm := LinearPMap.mem_domain_of_mem_graph (spectralCut_mem_graph U hU M x)
  have hym := LinearPMap.mem_domain_of_mem_graph (spectralCut_mem_graph V hV M y)
  let xc : (U.stoneGenerator hU).domain := ⟨spectralCut U hU M x,hxm⟩
  let yc : (V.stoneGenerator hV).domain := ⟨spectralCut V hV M y,hym⟩
  have hxv : U.stoneGenerator hU xc = spectralCutAction U hU M x :=
    ((LinearPMap.image_iff hxm).mpr (spectralCut_mem_graph U hU M x)).symm
  have hyv : V.stoneGenerator hV yc = spectralCutAction V hV M y :=
    ((LinearPMap.image_iff hym).mpr (spectralCut_mem_graph V hV M y)).symm
  have hm : (((((xc:E) ⊗ₜ[ℂ] (yc:F) : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F))),
      (((U.stoneGenerator hU xc ⊗ₜ[ℂ] (yc:F) : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F)) +
        ((((xc:E) ⊗ₜ[ℂ] V.stoneGenerator hV yc : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F))))) ∈
      algebraicTensorGraph U V hU hV :=
    Submodule.subset_span ⟨(xc,yc),rfl⟩
  have hmc := (algebraicTensorGraph U V hU hV).le_topologicalClosure hm
  simpa only [jointCutGraphMap,ContinuousLinearMap.prod_apply,jointCut,jointCutAction,
    add_apply,mapLCompletion_tmul,hxv,hyv,xc,yc] using hmc

theorem mem_graph_jointCut (U : StronglyContinuousGroup E) (V : StronglyContinuousGroup F)
    (hU : U.IsUnitary) (hV : V.IsUnitary) (M : ℝ)
    (x : (tensorGenerator U V hU hV).domain) :
    (jointCut U V hU hV M (x:Completion (E ⊗[ℂ] F)),
      jointCut U V hU hV M (tensorGenerator U V hU hV x)) ∈
      (tensorGenerator U V hU hV).graph := by
  have hd := hasDerivAt_stone_orbit (tensorGroup U V hU hV)
    (isUnitary_tensorGroup U V hU hV) x
  have hq := ((jointCut U V hU hV M).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  apply mem_graph_stone_of_hasDerivAt _ (isUnitary_tensorGroup U V hU hV)
  convert hq using 1
  · funext t
    exact jointCut_commute_group U V hU hV M t (x:Completion (E ⊗[ℂ] F))
  · exact ((jointCut U V hU hV M).map_smul Complex.I (tensorGenerator U V hU hV x)).symm

/-- The constructed self-adjoint tensor generator is exactly the closure
of the standard algebraic tensor-sum graph. There is no extra graph-domain
or tensor-closure assumption. -/
theorem closure_algebraicTensorGraph_eq (U : StronglyContinuousGroup E)
    (V : StronglyContinuousGroup F) (hU : U.IsUnitary) (hV : V.IsUnitary) :
    (algebraicTensorGraph U V hU hV).topologicalClosure =
      (tensorGenerator U V hU hV).graph := by
  apply le_antisymm (closure_algebraicTensorGraph_le U V hU hV)
  rintro ⟨x,y⟩ hxy
  have hxm := LinearPMap.mem_domain_of_mem_graph hxy
  let xd : (tensorGenerator U V hU hV).domain := ⟨x,hxm⟩
  have hy : y = tensorGenerator U V hU hV xd := (LinearPMap.image_iff hxm).mpr hxy
  rw [hy]
  have hmem (M : ℝ) :
      (jointCut U V hU hV M x,jointCut U V hU hV M (tensorGenerator U V hU hV xd)) ∈
        (algebraicTensorGraph U V hU hV).topologicalClosure := by
    have hb := jointCutGraphMap_mem_closure U V hU hV M x
    have hba : (jointCut U V hU hV M x,jointCutAction U V hU hV M x) ∈
        (tensorGenerator U V hU hV).graph := by
      simpa only [jointCutGraphMap,ContinuousLinearMap.prod_apply] using
        (closure_algebraicTensorGraph_le U V hU hV hb)
    have hval : jointCutAction U V hU hV M x =
        jointCut U V hU hV M (tensorGenerator U V hU hV xd) :=
      (tensorGenerator U V hU hV).mem_graph_snd_inj hba (mem_graph_jointCut U V hU hV M xd) rfl
    simpa only [jointCutGraphMap,ContinuousLinearMap.prod_apply,hval] using hb
  exact (algebraicTensorGraph U V hU hV).isClosed_topologicalClosure.mem_of_tendsto
    ((tendsto_jointCut U V hU hV x).prodMk_nhds
      (tendsto_jointCut U V hU hV (tensorGenerator U V hU hV xd))) (Eventually.of_forall hmem)

#print axioms jointCutGraphMap_mem_closure
#print axioms closure_algebraicTensorGraph_eq

end Cantor.TensorSpectrum
