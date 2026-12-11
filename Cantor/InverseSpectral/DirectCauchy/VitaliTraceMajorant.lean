module

public import Cantor.InverseSpectral.DirectCauchy.NontangentialClass
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory

/-! # Constructed lower-semicontinuous extended-valued trace majorants

Mathlib's actual Vitali--Caratheodory theorem constructs the majorant.
It may equal infinity on a Lebesgue-null set, which is essential for
arbitrary L1 data. No false assertion that its real `toReal` is globally
lower semicontinuous is made. Its literal real integral has the stated
bound, and its finite points genuinely dominate both trace norms.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Set
open scoped ENNReal NNReal

theorem exists_lowerSemicontinuous_trace_majorant {K : Set ℝ} (hK : MeasurableSet K)
    {plus minus : ℝ→ℂ} (hp : IntegrableOn plus K) (hm : IntegrableOn minus K)
    {epsilon : ℝ} (hepsilon : 0<epsilon) :
    ∃Psi : ℝ→ℝ≥0∞,LowerSemicontinuous Psi ∧
      (∀t∈K,ENNReal.ofReal (‖plus t‖+‖minus t‖)<Psi t) ∧
      (∀ᵐt∂(volume:Measure ℝ),Psi t<∞) ∧
      Integrable (fun t => (Psi t).toReal) ∧
      (∫t,(Psi t).toReal)<(∫t in K,‖plus t‖)+(∫t in K,‖minus t‖)+epsilon := by
  let f : ℝ→ℝ := K.indicator (fun t => ‖plus t‖+‖minus t‖)
  have hf0 : ∀t,0≤f t := indicator_nonneg (fun t _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hfi : Integrable f := (integrable_indicator_iff hK).mpr (hp.norm.add hm.norm)
  let fnn : ℝ→ℝ≥0 := fun t => ⟨f t,hf0 t⟩
  have hfnn : Integrable (fun t => (fnn t:ℝ)) := hfi
  obtain ⟨Psi,hstrict,hPsi,hfinite,hint,hbound⟩ :=
    exists_lt_lowerSemicontinuous_integral_gt_nnreal fnn hfnn hepsilon
  have hI : (∫t,(fnn t:ℝ))=(∫t in K,‖plus t‖)+(∫t in K,‖minus t‖) := by
    change (∫t,K.indicator (fun s => ‖plus s‖+‖minus s‖) t)=_
    rw [integral_indicator hK,integral_add hp.norm hm.norm]
  refine ⟨Psi,hPsi,?_,hfinite,hint,?_⟩
  · intro t ht
    have h := hstrict t
    rw [←ENNReal.ofReal_coe_nnreal] at h
    simpa only [fnn,f,indicator_of_mem ht] using! h
  · simpa only [hI] using! hbound

#print axioms exists_lowerSemicontinuous_trace_majorant

end Cantor.InverseSpectral.DirectCauchy
