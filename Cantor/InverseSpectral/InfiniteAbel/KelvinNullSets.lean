module

public import Cantor.InverseSpectral.InfiniteAbel.CompactGap
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # Actual Lebesgue null-set transport under reciprocal coordinates

The reciprocal inverse is smooth away from its one exceptional point.
Canonical differentiable-image null preservation and the zero singleton
measure prove the almost-everywhere pullback. No change-of-variables or
null-set preservation premise is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Filter MeasureTheory Set
open Cantor.InverseSpectral.DirectCauchy

theorem ae_spectralDecompactification {P : ℝ→Prop} (hP : ∀ᵐx∂volume,P x) :
    ∀ᵐt∂volume,P (spectralDecompactification t) := by
  let N : Set ℝ := {x|¬P x}
  have hN : volume N=0 := ae_iff.mp hP
  have hdiff : DifferentiableOn ℝ spectralCompactification (N\{(-1 : ℝ)}) := by
    intro x hx
    exact (hasDerivAt_spectralCompactification (by simpa only [mem_singleton_iff] using hx.2)).differentiableAt.differentiableWithinAt
  have hIm : volume (spectralCompactification '' (N\{(-1 : ℝ)}))=0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff
      (measure_mono_null diff_subset hN)
  have hsub : {t : ℝ|¬P (spectralDecompactification t)}⊆
      {0}∪spectralCompactification '' (N\{(-1 : ℝ)}) := by
    intro t ht
    by_cases ht0 : t=0
    · exact Or.inl ht0
    · refine Or.inr ⟨spectralDecompactification t,⟨ht,?_⟩,?_⟩
      · intro heq
        change spectralDecompactification t= -1 at heq
        have hInv : t⁻¹=0 := by
          dsimp only [spectralDecompactification] at heq
          linarith
        exact ht0 (inv_eq_zero.mp hInv)
      · simp only [spectralCompactification,spectralDecompactification,sub_add_cancel,inv_inv]
  exact ae_iff.mpr (measure_mono_null hsub (measure_union_null (by simp) hIm))

theorem ae_spectralDecompactification_restrict {E : Set ℝ} (hE : IsClosed E) (hmin : IsLeast E 0)
    {P : ℝ→Prop} (hP : ∀ᵐx∂volume.restrict E,P x) :
    ∀ᵐt∂volume.restrict (compactSpectrum E),t≠0 → P (spectralDecompactification t) := by
  have hc : ∀ᵐx∂volume,x∈E → P x := (ae_restrict_iff' hE.measurableSet).mp hP
  filter_upwards [ae_restrict_of_ae (ae_spectralDecompactification hc),
    ae_restrict_mem (isClosed_compactSpectrum hE hmin).measurableSet] with t ht htK ht0
  apply ht
  rcases htK with hzero|⟨x,hx,rfl⟩
  · exact False.elim (ht0 hzero)
  · simpa only [spectralDecompactification,spectralCompactification,inv_inv,add_sub_cancel_right] using hx

#print axioms ae_spectralDecompactification
#print axioms ae_spectralDecompactification_restrict

end Cantor.InverseSpectral.InfiniteAbel
