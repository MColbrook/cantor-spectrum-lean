module

public import Cantor.InverseSpectral.InfiniteAbel.CompactBoundaryWeights
public import Cantor.InverseSpectral.InfiniteAbel.ActualDivisorCauchy

/-! # Exact mass of the actual finite continuous boundary weights

The genuine Green critical references are actual Cauchy zeros. The proved
finite probability iteration therefore gives integral one for every
literal continuous compact-carrier product, without a normalization
assumption on the product.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem compactGreenReference_cauchy_zero {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) (j : ℕ) :
    resolventTransform (compactCauchyMeasure mu) (d.compactGreenReference hE hmin hU j : ℂ)=0 := by
  have hc := d.greenReference_in_gap hE hmin hU j
  have hcΩ : (d.greenReference hE hmin hU j : ℂ)∈(realCarrier E)ᶜ :=
    fun h=>(d.enumeration j).not_mem hc h.2
  have hcP : (d.greenReference hE hmin hU j : ℂ)≠-1 := by
    intro heq
    have hr := congrArg Complex.re heq
    simp only [ofReal_re,neg_re,one_re] at hr
    linarith [hmin.2 (d.enumeration j).left_mem,hc.1]
  have hd := (negativePoleGreenReference_spec d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density j).2.2.2
  have hdK := (physicalGreen_critical_iff_compact d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density hcΩ hcP).mp hd
  have hdK' : fderiv ℝ (originalKelvinGreen d.original) (d.compactGreenReference hE hmin hU j : ℂ)=0 := by
    simpa only [compactGreenReference,spectralCompactification,ofReal_inv,ofReal_add,ofReal_one] using! hdK
  have hkΩ : (d.compactGreenReference hE hmin hU j : ℂ)∈(realCarrier (compactSpectrum E))ᶜ := by
    intro h
    exact d.compactGreenReference_not_mem hE hmin hU j (by simpa only [ofReal_re] using h.2)
  exact (originalKelvinGreen_critical_iff_cauchy_zero d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density hmu hkΩ).mp hdK'

theorem integral_compactBoundaryWeight_eq_one {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) (n : ℕ) (theta : Divisors ℕ) :
    (∫t,d.compactBoundaryWeight hE hmin hU n theta t∂mu)=1 := by
  letI : IsProbabilityMeasure mu := hmu.1
  letI : IsProbabilityMeasure (compactCauchyMeasure mu) := ⟨by rw [compactCauchyMeasure_univ];simp⟩
  have hnull (j : ℕ) : compactCauchyMeasure mu
      (Ioo (spectralCompactification (d.enumeration j).right) (spectralCompactification (d.enumeration j).left))=0 :=
    compactCauchyMeasure_null_gap mu (compactified_gap_disjoint hmin (d.enumeration j))
  have hc (j : ℕ) := mem_compactified_gap hmin (d.enumeration j) (d.greenReference_in_gap hE hmin hU j)
  have hx (j : ℕ) := mem_closed_compactified_gap hmin (d.enumeration j)
    (gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j))
  have hcinj : Function.Injective (d.compactGreenReference hE hmin hU) := by
    intro i j heq
    exact d.greenReference_injective hE hmin hU (spectralCompactification_injective _ _ heq)
  have hm := finiteGapDivisorWeight_integrable_integral_one hnull hc hx hcinj
    (d.compactGreenReference_cauchy_zero hE hmin hU hmu) n
  have hmap := integral_map (measurable_subtype_coe.aemeasurable (μ := mu))
    (measurable_finiteGapDivisorWeight (d.compactGreenReference hE hmin hU) (d.compactDivisorNode theta) n).aestronglyMeasurable
  change (∫t,d.compactBoundaryWeight hE hmin hU n theta t∂mu)=1
  simp_rw [d.compactBoundaryWeight_apply hE hmin hU]
  exact hmap.symm.trans hm.2

#print axioms compactGreenReference_cauchy_zero
#print axioms integral_compactBoundaryWeight_eq_one

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
