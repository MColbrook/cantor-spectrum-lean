module

public import Cantor.InverseSpectral.InfiniteAbel.EvaluationSource.Algebra
public import Cantor.InverseSpectral.DirectCauchy.GapDivisorIteration.NodeRecovery

/-! # Actual compact Cauchy signs at every selected physical gap point

All inputs of genuine node recovery are discharged from the constructed
reciprocal gap family and the supplied actual probability witness.
The selected reference point is included, and endpoint divisor nodes
are retained. No Cauchy sign or nonvanishing premise is introduced.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex MeasureTheory
open scoped ComplexConjugate

theorem real_resolventTransform_eq_ofReal_re (nu : Measure ℝ) [IsFiniteMeasure nu] (q : ℝ) :
    resolventTransform nu (q:ℂ)=((resolventTransform nu (q:ℂ)).re:ℂ) := by
  have h := congrArg Complex.im (nu.resolventTransform_conj (q:ℂ))
  simp only [Complex.conj_ofReal,Complex.conj_im] at h
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    linarith

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem compact_divisor_cauchy_gap_factorization
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) (theta : Divisors ℕ)
    (nu : ProbabilityMeasure ℝ) (hs : (nu:Measure ℝ) (compactSpectrum E)ᶜ=0)
    (hprod : ∀z : ℂ,z.im≠0 → resolventTransform (nu:Measure ℝ) z=
      (∏'j,(z-(d.compactDivisorNode theta j:ℂ))/(z-(d.compactGreenReference hE hmin hU j:ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z)
    (k : ℕ) {r : ℝ} (hr : r∈(d.enumeration k).carrier) :
    ∃A : ℝ,0<A ∧ resolventTransform (nu:Measure ℝ) (spectralCompactification r:ℂ)=
      (((spectralCompactification r-d.compactDivisorNode theta k)*A:ℝ):ℂ) := by
  letI : IsProbabilityMeasure mu := hmu.1
  letI : IsProbabilityMeasure (compactCauchyMeasure mu) := ⟨by rw [compactCauchyMeasure_univ];simp⟩
  have hnonzero : compactCauchyMeasure mu≠0 := Measure.measure_univ_pos.mp (by simp)
  have hnullM (j : ℕ) : compactCauchyMeasure mu
      (Ioo (spectralCompactification (d.enumeration j).right) (spectralCompactification (d.enumeration j).left))=0 :=
    compactCauchyMeasure_null_gap mu (compactified_gap_disjoint hmin (d.enumeration j))
  have hnullN (j : ℕ) : (nu:Measure ℝ)
      (Ioo (spectralCompactification (d.enumeration j).right) (spectralCompactification (d.enumeration j).left))=0 := by
    apply measure_mono_null _ hs
    intro t ht htK
    exact Set.disjoint_left.mp (compactified_gap_disjoint hmin (d.enumeration j)) htK ht
  obtain ⟨A,hA,hfactor⟩ := real_cauchy_divisor_gap_factorization hnonzero hnullM hnullN
    (pairwise_disjoint_compactified_gaps hmin d.enumeration)
    (fun j => mem_compactified_gap hmin (d.enumeration j) (d.greenReference_in_gap hE hmin hU j))
    (fun j => mem_closed_compactified_gap hmin (d.enumeration j)
      (gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j)))
    (d.compactGreenReference_cauchy_zero hE hmin hU hmu)
    (d.summable_compact_divisor_displacements hE hmin hU hgap theta) hprod k
    (mem_compactified_gap hmin (d.enumeration k) hr)
  refine ⟨A,hA,?_⟩
  rw [real_resolventTransform_eq_ofReal_re,hfactor]
  rfl

theorem compact_divisor_cauchy_ne_zero_at_gap
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) (theta : Divisors ℕ)
    (nu : ProbabilityMeasure ℝ) (hs : (nu:Measure ℝ) (compactSpectrum E)ᶜ=0)
    (hprod : ∀z : ℂ,z.im≠0 → resolventTransform (nu:Measure ℝ) z=
      (∏'j,(z-(d.compactDivisorNode theta j:ℂ))/(z-(d.compactGreenReference hE hmin hU j:ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z)
    (k : ℕ) {r : ℝ} (hr : r∈(d.enumeration k).carrier)
    (hrx : r≠gapNode (d.enumeration k).left (d.enumeration k).right (theta k)) :
    resolventTransform (nu:Measure ℝ) (spectralCompactification r:ℂ)≠0 := by
  obtain ⟨A,hA,hfactor⟩ := d.compact_divisor_cauchy_gap_factorization hE hmin hU hmu hgap theta nu hs hprod k hr
  have hdiff : spectralCompactification r-d.compactDivisorNode theta k≠0 := by
    intro h
    exact hrx (spectralCompactification_injective _ _ (sub_eq_zero.mp h))
  rw [hfactor]
  exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hdiff hA.ne')

#print axioms Cantor.InverseSpectral.InfiniteAbel.real_resolventTransform_eq_ofReal_re
#print axioms compact_divisor_cauchy_gap_factorization
#print axioms compact_divisor_cauchy_ne_zero_at_gap

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
