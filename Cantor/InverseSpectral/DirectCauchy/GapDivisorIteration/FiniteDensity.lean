module

public import Cantor.InverseSpectral.DirectCauchy.GapDivisorIteration.Finite

/-! # The finite probability measure has the literal rational product density

The actual recursive measure equals the original measure weighted by
the finite real product. Its integrability and exact ordinary integral
one follow from the already proved probability theorem, without a
boundedness or normalization premise for that product.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Set TauCeti
open scoped Topology BigOperators ENNReal

def finiteGapDivisorWeight (c x : ℕ→ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∏j∈Finset.range n,gapDivisorWeight (c j) (x j) t

theorem measurable_finiteGapDivisorWeight (c x : ℕ→ℝ) (n : ℕ) :
    Measurable (finiteGapDivisorWeight c x n) := by
  unfold finiteGapDivisorWeight gapDivisorWeight
  fun_prop

theorem finiteGapDivisorWeight_nonneg_ae {mu : Measure ℝ} {a b c x : ℕ→ℝ}
    (hnull : ∀j,mu (Ioo (a j) (b j))=0)
    (hc : ∀j,c j∈Ioo (a j) (b j)) (hx : ∀j,x j∈Icc (a j) (b j)) (n : ℕ) :
    ∀ᵐt∂mu,0≤finiteGapDivisorWeight c x n t := by
  have hall : ∀ᵐt∂mu,∀j,0≤gapDivisorWeight (c j) (x j) t :=
    ae_all_iff.mpr (fun j => gapDivisorWeight_nonneg_ae (hnull j) (hc j) (hx j))
  filter_upwards [hall] with t ht
  exact Finset.prod_nonneg (fun j _ => ht j)

theorem finiteGapDivisorMeasure_eq_withDensity {mu : Measure ℝ} {a b c x : ℕ→ℝ}
    (hnull : ∀j,mu (Ioo (a j) (b j))=0)
    (hc : ∀j,c j∈Ioo (a j) (b j)) (hx : ∀j,x j∈Icc (a j) (b j)) (n : ℕ) :
    finiteGapDivisorMeasure mu c x n=
      mu.withDensity (fun t => ENNReal.ofReal (finiteGapDivisorWeight c x n t)) := by
  induction n with
  | zero => simp [finiteGapDivisorMeasure,finiteGapDivisorWeight]
  | succ n ih =>
      have hm : Measurable (fun t => ENNReal.ofReal (finiteGapDivisorWeight c x n t)) :=
        (measurable_finiteGapDivisorWeight c x n).ennreal_ofReal
      have hw : Measurable (fun t => ENNReal.ofReal (gapDivisorWeight (c n) (x n) t)) := by
        unfold gapDivisorWeight
        fun_prop
      rw [finiteGapDivisorMeasure,gapDivisorMeasure,ih,←withDensity_mul mu hm hw]
      apply withDensity_congr_ae
      filter_upwards [finiteGapDivisorWeight_nonneg_ae hnull hc hx n] with t ht
      change ENNReal.ofReal (finiteGapDivisorWeight c x n t)*
        ENNReal.ofReal (gapDivisorWeight (c n) (x n) t)=_
      rw [←ENNReal.ofReal_mul ht]
      congr 1
      exact (Finset.prod_range_succ _ n).symm

theorem finiteGapDivisorWeight_integrable_integral_one
    {mu : Measure ℝ} [IsProbabilityMeasure mu] {a b c x : ℕ→ℝ}
    (hnull : ∀j,mu (Ioo (a j) (b j))=0)
    (hc : ∀j,c j∈Ioo (a j) (b j)) (hx : ∀j,x j∈Icc (a j) (b j))
    (hcinj : Function.Injective c) (hzero : ∀j,resolventTransform mu (c j:ℂ)=0)
    (n : ℕ) : Integrable (finiteGapDivisorWeight c x n) mu ∧
      (∫t,finiteGapDivisorWeight c x n t∂mu)=1 := by
  have hprob := (finiteGapDivisorMeasure_invariants hnull hc hx hcinj hzero n).1
  have hmass := hprob.measure_univ
  rw [finiteGapDivisorMeasure_eq_withDensity hnull hc hx n,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hmass
  have hpos := finiteGapDivisorWeight_nonneg_ae hnull hc hx n
  have hi : Integrable (finiteGapDivisorWeight c x n) mu := by
    refine ⟨(measurable_finiteGapDivisorWeight c x n).aestronglyMeasurable,?_⟩
    apply (hasFiniteIntegral_iff_ofReal hpos).mpr
    rw [hmass]
    exact ENNReal.one_lt_top
  refine ⟨hi,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hi hpos] at hmass
  have hreal := congrArg ENNReal.toReal hmass
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hpos),ENNReal.toReal_one] using hreal

#print axioms measurable_finiteGapDivisorWeight
#print axioms finiteGapDivisorWeight_nonneg_ae
#print axioms finiteGapDivisorMeasure_eq_withDensity
#print axioms finiteGapDivisorWeight_integrable_integral_one

end Cantor.InverseSpectral.DirectCauchy
