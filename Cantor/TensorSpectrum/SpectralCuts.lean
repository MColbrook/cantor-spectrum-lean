module

public import Cantor.TensorSpectrum.GraphAction

/-! # Bounded spectral cuts of the genuine factor generators -/

@[expose] public section

noncomputable section

namespace Cantor.TensorSpectrum

open TauCeti TauCeti.Semigroups MeasureTheory Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def spectralCut (U : StronglyContinuousGroup E) (hU : U.IsUnitary) (M : ℝ) : E →L[ℂ] E :=
  (stonePVM U hU).proj {s : ℝ | ‖(s:ℂ)‖ ≤ M}
    (measurableSet_le Complex.measurable_ofReal.norm measurable_const)

def spectralCutAction (U : StronglyContinuousGroup E) (hU : U.IsUnitary) (M : ℝ) : E →L[ℂ] E :=
  (stonePVM U hU).integral
    (BoundedBorelFunction.truncate (fun s : ℝ => (s:ℂ)) Complex.measurable_ofReal M)

theorem spectralCut_mem_graph (U : StronglyContinuousGroup E) (hU : U.IsUnitary)
    (M : ℝ) (x : E) :
    (spectralCut U hU M x,spectralCutAction U hU M x) ∈ (U.stoneGenerator hU).graph := by
  let P := stonePVM U hU
  have heq : P.spectralIntegral (fun s : ℝ => (s:ℂ)) Complex.measurable_ofReal =
      U.stoneGenerator hU := (U.isSelfAdjoint_stoneGenerator hU).spectralIntegral_ofReal_spectralPVM
  rw [← heq]
  have hmem := P.proj_norm_le_mem_spectralIntegral_domain Complex.measurable_ofReal M x
  have hval := P.spectralIntegral_proj_norm_le_eq_integral_truncate Complex.measurable_ofReal M x
  convert (P.spectralIntegral (fun s : ℝ => (s:ℂ)) Complex.measurable_ofReal).mem_graph
    ⟨spectralCut U hU M x,hmem⟩ using 1
  apply Prod.ext
  · rfl
  · exact hval.symm

theorem spectralCut_norm_le_one (U : StronglyContinuousGroup E) (hU : U.IsUnitary) (M : ℝ) :
    ‖spectralCut U hU M‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [spectralCut,one_mul] using (stonePVM U hU).norm_proj_apply_le
    {s : ℝ | ‖(s:ℂ)‖ ≤ M} (measurableSet_le Complex.measurable_ofReal.norm measurable_const) x

theorem tendsto_spectralCut (U : StronglyContinuousGroup E) (hU : U.IsUnitary) (x : E) :
    Tendsto (fun M : ℝ => spectralCut U hU M x) atTop (𝓝 x) :=
  (stonePVM U hU).tendsto_proj_norm_le_apply Complex.measurable_ofReal x

theorem spectralCut_commute_group (U : StronglyContinuousGroup E) (hU : U.IsUnitary)
    (M t : ℝ) (x : E) : U t (spectralCut U hU M x) = spectralCut U hU M (U t x) := by
  exact ((U.isSelfAdjoint_stoneGenerator hU).spectralPVM_proj_apply_comm hU
    (U.complexGenerator_eq_I_smul_stoneGenerator hU)
    (measurableSet_le Complex.measurable_ofReal.norm measurable_const) t x).symm

#print axioms spectralCut_mem_graph
#print axioms tendsto_spectralCut
#print axioms spectralCut_commute_group

end Cantor.TensorSpectrum
