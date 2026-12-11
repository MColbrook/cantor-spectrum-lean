module

public import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-! # The actual half-power integral from a weak-one distribution bound

This specializes TauCeti's proved layer-cake power-tail theorem. The
function may take infinity on a null set; no global finiteness is assumed.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.DirectCauchy

open MeasureTheory Set TauCeti
open scoped ENNReal

theorem lintegral_half_rpow_le_of_weak_one {X : Type*} [MeasurableSpace X]
    (mu : Measure X) {f : X→ℝ≥0∞} (hf : AEMeasurable f mu) {W : ℝ≥0∞}
    (hweak : ∀s : ℝ≥0∞,s*mu {x|s<f x}≤W) :
    (∫⁻x,f x^(1/2:ℝ)∂mu)≤mu univ+W := by
  have htail (t : ℝ) (ht : 1<t) :
      mu {x|ENNReal.ofReal t<f x}≤ENNReal.ofReal (t^(-(1:ℝ)))*W := by
    have ht0 : 0<t := zero_lt_one.trans ht
    have hdiv : mu {x|ENNReal.ofReal t<f x}≤W/ENNReal.ofReal t := by
      apply (ENNReal.le_div_iff_mul_le
        (Or.inl (ENNReal.ofReal_pos.mpr ht0).ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
      simpa only [mul_comm] using hweak (ENNReal.ofReal t)
    simpa only [Real.rpow_neg_one,ENNReal.ofReal_inv_of_pos ht0,div_eq_mul_inv,mul_comm]
      using hdiv
  have h := lintegral_rpow_le_of_measure_lt_le_rpow_mul mu hf
    (p:=1/2) (ε:=1) (m:=1) (by norm_num) (by norm_num) (by norm_num) htail
  norm_num at h ⊢
  exact h

theorem lintegral_half_rpow_lt_top_of_weak_one {X : Type*} [MeasurableSpace X]
    (mu : Measure X) [IsFiniteMeasure mu] {f : X→ℝ≥0∞}
    (hf : AEMeasurable f mu) {W : ℝ≥0∞} (hW : W<∞)
    (hweak : ∀s : ℝ≥0∞,s*mu {x|s<f x}≤W) :
    (∫⁻x,f x^(1/2:ℝ)∂mu)<∞ :=
  (lintegral_half_rpow_le_of_weak_one mu hf hweak).trans_lt
    (ENNReal.add_lt_top.mpr ⟨measure_lt_top mu univ,hW⟩)

#print axioms lintegral_half_rpow_le_of_weak_one
#print axioms lintegral_half_rpow_lt_top_of_weak_one

end Cantor.InverseSpectral.DirectCauchy
