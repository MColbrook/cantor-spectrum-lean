module

public import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-! # Genuine L1 integrability and pointwise sums from the norm budget

Tonelli gives almost-everywhere absolute summability from the actual
summable norm integrals. Canonical dominated-series integrability then
applies to the literal pointwise tsum, with no supplied convergence field.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Filter MeasureTheory
open scoped ENNReal

theorem integrable_series_of_summable_norm_integrals {alpha : Type*} [MeasurableSpace alpha]
    {mu : Measure alpha} {G : ℕ→alpha→ℝ}
    (hG : ∀n,Integrable (G n) mu)
    (hs : Summable (fun n=>∫x,‖G n x‖∂mu)) :
    Integrable (fun x=>∑'n,G n x) mu ∧
      ∀ᵐx∂mu,HasSum (fun n=>G n x) (∑'n,G n x) := by
  have hlin : (∫⁻x,∑'n,‖G n x‖ₑ∂mu)<∞ := by
    calc
      _=∑'n,∫⁻x,‖G n x‖ₑ∂mu := lintegral_tsum (fun n=>(hG n).aestronglyMeasurable.eNorm)
      _=∑'n,ENNReal.ofReal (∫x,‖G n x‖∂mu) :=
        tsum_congr (fun n=>(ofReal_integral_norm_eq_lintegral_eNorm (hG n)).symm)
      _=ENNReal.ofReal (∑'n,∫x,‖G n x‖∂mu) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n=>integral_nonneg (fun x=>norm_nonneg _)) hs).symm
      _<∞ := ENNReal.ofReal_lt_top
  have hae := ae_lt_top' (AEMeasurable.tsum (fun n=>(hG n).aestronglyMeasurable.eNorm)) hlin.ne
  have hsum : ∀ᵐx∂mu,HasSum (fun n=>G n x) (∑'n,G n x) := by
    filter_upwards [hae] with x hx
    exact (Summable.of_norm (tsum_eNorm_ne_top_iff_summable_norm.mp hx.ne)).hasSum
  exact ⟨TauCeti.integrable_of_hasSum_of_summable_integral_norm hG hs hsum,hsum⟩

#print axioms integrable_series_of_summable_norm_integrals

end Cantor.InverseSpectral.InfiniteAbel
