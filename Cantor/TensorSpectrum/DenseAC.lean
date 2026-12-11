module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Null
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion

/-!
# Absolute continuity on a dense span

This is the density step in the proof of Lemma 4.2. It concerns the actual
diagonal measures of a projection-valued measure, and uses their null-set
projections. It does not assume a spectral identity for a tensor operator.
Canonical TauCeti's PVM and completed Hilbert tensor-product proofs are reused
with attribution in ATTRIBUTION.md. This module targets the canonical 4.37 port.
-/

public section

namespace Cantor.TensorSpectrum

open Set MeasureTheory TauCeti UniformSpace
open scoped TensorProduct

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A PVM is purely absolutely continuous if its diagonal measures are
absolutely continuous on any set of vectors with dense linear span. -/
theorem absolutelyContinuous_of_dense_span (P : ProjValMeasure X H) (nu : Measure X)
    {S : Set H} (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (hAC : ∀ x ∈ S, P.diag x ≪ nu) : ∀ x : H, P.diag x ≪ nu := by
  intro x B hB
  let T := toMeasurable nu B
  have hT : MeasurableSet T := measurableSet_toMeasurable nu B
  have hnu : nu T = 0 := by simpa only [T, measure_toMeasurable] using hB
  have hker : Submodule.span ℂ S ≤ (P.proj T hT).ker := by
    apply Submodule.span_le.mpr
    intro y hy
    exact (P.diag_apply_eq_zero_iff hT y).mp (hAC y hy hnu)
  have hclosure : (Submodule.span ℂ S).topologicalClosure ≤ (P.proj T hT).ker :=
    (Submodule.span ℂ S).topologicalClosure_minimal hker (P.proj T hT).isClosed_ker
  have hx : x ∈ (P.proj T hT).ker := hclosure (by rw [hS]; trivial)
  have hzero : P.diag x T = 0 := (P.diag_apply_eq_zero_iff hT x).mpr hx
  exact measure_mono_null (subset_toMeasurable nu B) hzero

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- For a PVM on a completed Hilbert tensor product, it suffices to check
absolute continuity of the diagonal measures on elementary tensors. -/
theorem absolutelyContinuous_of_pure_tensors
    (P : ProjValMeasure X (Completion (E ⊗[ℂ] F))) (nu : Measure X)
    (hAC : ∀ (x : E) (y : F),
      P.diag ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F)) ≪ nu) :
    ∀ z, P.diag z ≪ nu := by
  apply absolutelyContinuous_of_dense_span P nu (TensorProduct.dense_span_coe_tmul ℂ E F)
  rintro _ ⟨⟨x,y⟩,rfl⟩
  exact hAC x y

#print axioms absolutelyContinuous_of_dense_span
#print axioms absolutelyContinuous_of_pure_tensors

end Cantor.TensorSpectrum
