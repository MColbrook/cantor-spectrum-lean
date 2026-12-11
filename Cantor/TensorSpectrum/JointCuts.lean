module

public import Cantor.TensorSpectrum.SpectralCuts

/-! # Actual rectangular spectral cuts on the tensor product -/

@[expose] public section

noncomputable section

namespace Cantor.TensorSpectrum

open TauCeti.Semigroups UniformSpace TensorProduct Filter Set
open scoped Topology TensorProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def jointCut (U : StronglyContinuousGroup E) (V : StronglyContinuousGroup F)
    (hU : U.IsUnitary) (hV : V.IsUnitary) (M : ℝ) :
    Completion (E ⊗[ℂ] F) →L[ℂ] Completion (E ⊗[ℂ] F) :=
  mapLCompletion (spectralCut U hU M) (spectralCut V hV M)

theorem norm_jointCut_le_one (U : StronglyContinuousGroup E) (V : StronglyContinuousGroup F)
    (hU : U.IsUnitary) (hV : V.IsUnitary) (M : ℝ) : ‖jointCut U V hU hV M‖ ≤ 1 :=
  (norm_mapLCompletion_le _ _).trans (by
    simpa only [one_mul] using
      mul_le_mul (spectralCut_norm_le_one U hU M) (spectralCut_norm_le_one V hV M)
        (norm_nonneg _) zero_le_one)

theorem tendsto_jointCut (U : StronglyContinuousGroup E) (V : StronglyContinuousGroup F)
    (hU : U.IsUnitary) (hV : V.IsUnitary) (z : Completion (E ⊗[ℂ] F)) :
    Tendsto (fun M : ℝ => jointCut U V hU hV M z) atTop (𝓝 z) := by
  have hd := Submodule.dense_iff_topologicalClosure_eq_top.mpr (dense_span_coe_tmul ℂ E F)
  apply ContinuousLinearMap.tendsto_apply_of_dense hd
    (f := jointCut U V hU hV) (g := ContinuousLinearMap.id ℂ _) (C := 1)
    (Eventually.of_forall (norm_jointCut_le_one U V hU hV))
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨x,y⟩,rfl⟩ := hw
    have hp := (tendsto_spectralCut U hU x).prodMk_nhds (tendsto_spectralCut V hV y)
    have ht := ((continuous_tmul : Continuous (fun p : E×F => p.1 ⊗ₜ[ℂ] p.2)).tendsto (x,y)).comp hp
    have hc := (Completion.continuous_coe (E ⊗[ℂ] F)).continuousAt.tendsto.comp ht
    have hc' : Tendsto (fun M : ℝ =>
        (((spectralCut U hU M x) ⊗ₜ[ℂ] (spectralCut V hV M y) : E ⊗[ℂ] F) :
          Completion (E ⊗[ℂ] F))) atTop (𝓝 ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F))) :=
      hc.congr' (Eventually.of_forall fun _ => rfl)
    simpa only [jointCut,mapLCompletion_tmul,ContinuousLinearMap.id_apply] using hc'
  | zero => simpa only [map_zero] using tendsto_const_nhds
  | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
  | smul c x _ hx => simpa only [map_smul] using hx.const_smul c

theorem jointCut_commute_group (U : StronglyContinuousGroup E) (V : StronglyContinuousGroup F)
    (hU : U.IsUnitary) (hV : V.IsUnitary) (M t : ℝ) (z : Completion (E ⊗[ℂ] F)) :
    tensorGroup U V hU hV t (jointCut U V hU hV M z) =
      jointCut U V hU hV M (tensorGroup U V hU hV t z) := by
  have hc : (tensorOperator U V hU hV t).comp (jointCut U V hU hV M) =
      (jointCut U V hU hV M).comp (tensorOperator U V hU hV t) := by
    apply TensorProduct.completion_ext
    intro x y
    simp only [ContinuousLinearMap.comp_apply,jointCut,mapLCompletion_tmul,
      tensorOperator_coe_tmul,spectralCut_commute_group]
  exact congrArg (fun T : Completion (E ⊗[ℂ] F) →L[ℂ] Completion (E ⊗[ℂ] F) => T z) hc

#print axioms tendsto_jointCut
#print axioms jointCut_commute_group

end Cantor.TensorSpectrum
