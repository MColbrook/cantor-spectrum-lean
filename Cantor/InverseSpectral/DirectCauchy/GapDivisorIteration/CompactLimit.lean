module

public import Cantor.InverseSpectral.DirectCauchy.GapDivisorIteration.Finite
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.Sequences
public import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

/-! # Actual compact probability limits of finite divisor measures

Prokhorov compactness gives an actual supported probability measure.
Canonical weak continuity of the resolvent gives its actual Cauchy
transform, rather than a postulated positive representation of a limit.
Absolute continuity of the limiting measure is not inferred from weak
convergence; that requires the separate analytic density argument.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Set TauCeti
open scoped Topology NNReal ENNReal

theorem isCompact_supported_probabilities {K : Set ℝ} (hK : IsCompact K) :
    IsCompact {mu : ProbabilityMeasure ℝ | (mu:Measure ℝ) Kᶜ=0} := by
  have hcomp := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (K:=fun _ : ℕ => K) (u:=fun _ : ℕ => (0:ℝ≥0)) tendsto_const_nhds
    (fun _ => hK) (Or.inl inferInstance)
  simpa only [le_zero_iff,ProbabilityMeasure.null_iff_toMeasure_null,forall_const] using hcomp

theorem exists_subseq_supported_probability_cauchy_limit
    {K : Set ℝ} (hK : IsCompact K) (mu : ℕ→ProbabilityMeasure ℝ)
    (hsupport : ∀n,(mu n:Measure ℝ) Kᶜ=0) :
    ∃nu : ProbabilityMeasure ℝ,(nu:Measure ℝ) Kᶜ=0 ∧
      ∃s : ℕ→ℕ,StrictMono s ∧ Tendsto (mu∘s) atTop (𝓝 nu) ∧
        ∀z : ℂ,z.im≠0→
          Tendsto (fun n => resolventTransform (mu (s n):Measure ℝ) z) atTop
            (𝓝 (resolventTransform (nu:Measure ℝ) z)) := by
  obtain ⟨nu,hnu,s,hs,hlim⟩ := (isCompact_supported_probabilities hK).tendsto_subseq hsupport
  refine ⟨nu,hnu,s,hs,hlim,?_⟩
  intro z hz
  exact ProbabilityMeasure.tendsto_resolventTransform_of_tendsto hlim hz

theorem exists_actual_finite_divisor_probability_limit
    {mu : Measure ℝ} [IsProbabilityMeasure mu] {K : Set ℝ}
    (hK : IsCompact K) (hsupport : mu Kᶜ=0) {a b c x : ℕ→ℝ}
    (hnull : ∀j,mu (Ioo (a j) (b j))=0)
    (hc : ∀j,c j∈Ioo (a j) (b j)) (hx : ∀j,x j∈Icc (a j) (b j))
    (hcinj : Function.Injective c) (hzero : ∀j,resolventTransform mu (c j:ℂ)=0) :
    ∃nu : ProbabilityMeasure ℝ,(nu:Measure ℝ) Kᶜ=0 ∧
      ∃s : ℕ→ℕ,StrictMono s ∧
        ∀z : ℂ,z.im≠0→
          Tendsto (fun n => resolventTransform (finiteGapDivisorMeasure mu c x (s n)) z)
            atTop (𝓝 (resolventTransform (nu:Measure ℝ) z)) := by
  let ms : ℕ→ProbabilityMeasure ℝ := fun n =>
    ⟨finiteGapDivisorMeasure mu c x n,
      (finiteGapDivisorMeasure_invariants hnull hc hx hcinj hzero n).1⟩
  have hsupport' (n : ℕ) : (ms n:Measure ℝ) Kᶜ=0 :=
    (finiteGapDivisorMeasure_invariants hnull hc hx hcinj hzero n).2.1 hsupport
  obtain ⟨nu,hnu,s,hs,hweak,hct⟩ :=
    exists_subseq_supported_probability_cauchy_limit hK ms hsupport'
  exact ⟨nu,hnu,s,hs,hct⟩

#print axioms isCompact_supported_probabilities
#print axioms exists_subseq_supported_probability_cauchy_limit
#print axioms exists_actual_finite_divisor_probability_limit

end Cantor.InverseSpectral.DirectCauchy
