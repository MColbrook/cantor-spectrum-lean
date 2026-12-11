module

public import Cantor.InverseSpectral.DirectCauchy.GapDivisorCauchyTransform

/-! # Finite actual gap-divisor transforms

The recursively defined measures are genuine positive probability
measures. Absolute continuity preserves every charge-free gap, and the
single-factor identity preserves every unused reference zero. The
finite product formula is therefore obtained without a positivity or
Cauchy-representation assumption about the product.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Set TauCeti
open Cantor.InverseSpectral.Comb
open scoped Topology BigOperators

def finiteGapDivisorMeasure (mu : Measure ℝ) (c x : ℕ→ℝ) : ℕ→Measure ℝ
  | 0 => mu
  | n+1 => gapDivisorMeasure (finiteGapDivisorMeasure mu c x n) (c n) (x n)

theorem finiteGapDivisorMeasure_invariants
    {mu : Measure ℝ} [IsProbabilityMeasure mu] {a b c x : ℕ→ℝ}
    (hnull : ∀j,mu (Ioo (a j) (b j))=0)
    (hc : ∀j,c j∈Ioo (a j) (b j)) (hx : ∀j,x j∈Icc (a j) (b j))
    (hcinj : Function.Injective c) (hzero : ∀j,resolventTransform mu (c j:ℂ)=0)
    (n : ℕ) :
    IsProbabilityMeasure (finiteGapDivisorMeasure mu c x n) ∧
      finiteGapDivisorMeasure mu c x n≪mu ∧
      ∀ j, n ≤ j → resolventTransform (finiteGapDivisorMeasure mu c x n) (c j:ℂ)=0 := by
  induction n with
  | zero =>
      change IsProbabilityMeasure mu ∧ mu≪mu ∧ ∀ j, 0 ≤ j → resolventTransform mu (c j:ℂ)=0
      exact ⟨inferInstance,Measure.AbsolutelyContinuous.rfl,fun j _ => hzero j⟩
  | succ n ih =>
      letI : IsProbabilityMeasure (finiteGapDivisorMeasure mu c x n) := ih.1
      have hnulln := ih.2.1 (hnull n)
      have hzeron := ih.2.2 n le_rfl
      refine ⟨gapDivisorMeasure_isProbability hnulln (hc n) (hx n) hzeron,
        (withDensity_absolutelyContinuous _ _).trans ih.2.1,?_⟩
      intro j hj
      have hnullj := ih.2.1 (hnull j)
      have hz := complex_not_mem_image_support (not_mem_support_of_null_gap hnullj (hc j))
      have hne : (c j:ℂ)≠(c n:ℂ) := by
        intro heq
        have hjn := hcinj (Complex.ofReal_injective heq)
        omega
      change resolventTransform (gapDivisorMeasure (finiteGapDivisorMeasure mu c x n) (c n) (x n)) (c j:ℂ)=0
      rw [resolventTransform_gapDivisorMeasure hnulln (hc n) (hx n) hzeron hz hne,
        ih.2.2 j (by omega),mul_zero]

theorem finiteGapDivisorMeasure_null_gap
    {mu : Measure ℝ} [IsProbabilityMeasure mu] {a b c x : ℕ→ℝ}
    (hnull : ∀j,mu (Ioo (a j) (b j))=0)
    (hc : ∀j,c j∈Ioo (a j) (b j)) (hx : ∀j,x j∈Icc (a j) (b j))
    (hcinj : Function.Injective c) (hzero : ∀j,resolventTransform mu (c j:ℂ)=0)
    (n j : ℕ) : finiteGapDivisorMeasure mu c x n (Ioo (a j) (b j))=0 :=
  (finiteGapDivisorMeasure_invariants hnull hc hx hcinj hzero n).2.1 (hnull j)

theorem resolventTransform_finiteGapDivisorMeasure
    {mu : Measure ℝ} [IsProbabilityMeasure mu] {a b c x : ℕ→ℝ}
    (hnull : ∀j,mu (Ioo (a j) (b j))=0)
    (hc : ∀j,c j∈Ioo (a j) (b j)) (hx : ∀j,x j∈Icc (a j) (b j))
    (hcinj : Function.Injective c) (hzero : ∀j,resolventTransform mu (c j:ℂ)=0)
    (n : ℕ) {z : ℂ} (hz : z∉algebraMap ℝ ℂ '' mu.support)
    (hzc : ∀j,j<n→z≠(c j:ℂ)) :
    resolventTransform (finiteGapDivisorMeasure mu c x n) z=
      (∏j∈Finset.range n,(z-(x j:ℂ))/(z-(c j:ℂ)))*resolventTransform mu z := by
  induction n with
  | zero => simp [finiteGapDivisorMeasure]
  | succ n ih =>
      have hinv := finiteGapDivisorMeasure_invariants hnull hc hx hcinj hzero n
      letI : IsProbabilityMeasure (finiteGapDivisorMeasure mu c x n) := hinv.1
      have hnulln := hinv.2.1 (hnull n)
      have hzeron := hinv.2.2 n le_rfl
      have hzn : z∉algebraMap ℝ ℂ '' (finiteGapDivisorMeasure mu c x n).support := by
        rintro ⟨t,ht,heq⟩
        exact hz ⟨t,hinv.2.1.support_mono ht,heq⟩
      change resolventTransform (gapDivisorMeasure (finiteGapDivisorMeasure mu c x n) (c n) (x n)) z=_
      rw [resolventTransform_gapDivisorMeasure hnulln (hc n) (hx n) hzeron hzn
        (hzc n (by omega)),ih (fun j hj => hzc j (by omega)),Finset.prod_range_succ]
      ring

theorem finiteGapDivisorMeasure_absolutelyContinuous_of
    {mu rho : Measure ℝ} [IsProbabilityMeasure mu] {a b c x : ℕ→ℝ}
    (hnull : ∀j,mu (Ioo (a j) (b j))=0)
    (hc : ∀j,c j∈Ioo (a j) (b j)) (hx : ∀j,x j∈Icc (a j) (b j))
    (hcinj : Function.Injective c) (hzero : ∀j,resolventTransform mu (c j:ℂ)=0)
    (hmu : mu≪rho) (n : ℕ) : finiteGapDivisorMeasure mu c x n≪rho :=
  (finiteGapDivisorMeasure_invariants hnull hc hx hcinj hzero n).2.1.trans hmu

#print axioms finiteGapDivisorMeasure_invariants
#print axioms finiteGapDivisorMeasure_null_gap
#print axioms resolventTransform_finiteGapDivisorMeasure
#print axioms finiteGapDivisorMeasure_absolutelyContinuous_of

end Cantor.InverseSpectral.DirectCauchy
