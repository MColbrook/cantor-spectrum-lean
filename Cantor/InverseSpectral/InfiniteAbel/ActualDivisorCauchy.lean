module

public import Cantor.InverseSpectral.InfiniteAbel.CompactDivisorGeometry
public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenCauchy
public import Cantor.InverseSpectral.DirectCauchy.GapDivisorIteration.InfiniteProduct

/-! # The actual original divisor product is a genuine probability transform

All hypotheses of the checked finite probability iteration and compact
limit are discharged by the original spectral data: genuine Green
critical references give the actual Cauchy zeros, reciprocal coordinates
give null gaps and endpoint nodes, and physical summable gap widths give
the required displacements. No Pick, measure or zero condition is added
to the original realization inputs. The limiting measure is not being
asserted absolutely continuous here.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.Operators Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem exists_actual_compact_divisor_probability {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E=>g.width)) (theta : Divisors ℕ) :
    ∃nu : ProbabilityMeasure ℝ,(nu : Measure ℝ) (compactSpectrum E)ᶜ=0 ∧
      ∀z : ℂ,z.im≠0 → resolventTransform (nu : Measure ℝ) z=
        (∏'j,(z-(spectralCompactification (gapNode (d.enumeration j).left (d.enumeration j).right (theta j)) : ℂ))/
          (z-(spectralCompactification (d.greenReference hE hmin hU j) : ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z := by
  letI : IsProbabilityMeasure mu := hmu.1
  letI : IsProbabilityMeasure (compactCauchyMeasure mu) := ⟨by rw [compactCauchyMeasure_univ];simp⟩
  have hK := isCompact_compactSpectrum hE hmin
  have hsupport : compactCauchyMeasure mu (compactSpectrum E)ᶜ=0 := by
    rw [compactCauchyMeasure,Measure.map_apply measurable_subtype_coe hK.isClosed.measurableSet.compl]
    have heq : Subtype.val ⁻¹' (compactSpectrum E)ᶜ=(∅ : Set (compactSpectrum E)) := by
      ext t
      simp only [mem_preimage,mem_compl_iff,mem_empty_iff_false,iff_false]
      exact not_not.mpr t.property
    rw [heq,measure_empty]
  have hnull (j : ℕ) : compactCauchyMeasure mu
      (Ioo (spectralCompactification (d.enumeration j).right) (spectralCompactification (d.enumeration j).left))=0 :=
    compactCauchyMeasure_null_gap mu (compactified_gap_disjoint hmin (d.enumeration j))
  have hc (j : ℕ) := mem_compactified_gap hmin (d.enumeration j) (d.greenReference_in_gap hE hmin hU j)
  have hx (j : ℕ) := mem_closed_compactified_gap hmin (d.enumeration j)
    (gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j))
  have hcinj : Function.Injective (fun j=>spectralCompactification (d.greenReference hE hmin hU j)) := by
    intro i j heq
    exact d.greenReference_injective hE hmin hU (spectralCompactification_injective _ _ heq)
  have hzero (j : ℕ) : resolventTransform (compactCauchyMeasure mu)
      (spectralCompactification (d.greenReference hE hmin hU j) : ℂ)=0 := by
    have hcPhys := d.greenReference_in_gap hE hmin hU j
    have hc0 := (hmin.2 (d.enumeration j).left_mem).trans hcPhys.1.le
    have hcΩ : (d.greenReference hE hmin hU j : ℂ)∈(realCarrier E)ᶜ :=
      fun h=>(d.enumeration j).not_mem hcPhys h.2
    have hcP : (d.greenReference hE hmin hU j : ℂ)≠-1 := by
      intro heq
      have hr := congrArg Complex.re heq
      simp only [ofReal_re,neg_re,one_re] at hr
      linarith
    have hd := (negativePoleGreenReference_spec d.enumeration d.original d.labels d.original_left d.original_right
      hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density j).2.2.2
    have hdK := (physicalGreen_critical_iff_compact d.enumeration d.original d.labels d.original_left d.original_right
      hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density hcΩ hcP).mp hd
    have hdK' : fderiv ℝ (originalKelvinGreen d.original)
        (spectralCompactification (d.greenReference hE hmin hU j) : ℂ)=0 := by
      simpa only [spectralCompactification,ofReal_inv,ofReal_add,ofReal_one] using! hdK
    have hkΩ : (spectralCompactification (d.greenReference hE hmin hU j) : ℂ)∈(realCarrier (compactSpectrum E))ᶜ := by
      intro h
      exact Set.disjoint_left.mp (compactified_gap_disjoint hmin (d.enumeration j))
        (by simpa only [ofReal_re] using h.2) (hc j)
    exact (originalKelvinGreen_critical_iff_cauchy_zero d.enumeration d.original d.labels d.original_left d.original_right
      hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density hmu hkΩ).mp hdK'
  exact exists_probability_cauchy_transform_infinite_divisor_product hK hsupport hnull hc hx hcinj hzero
    (d.summable_compact_divisor_displacements hE hmin hU hgap theta)

#print axioms exists_actual_compact_divisor_probability

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
