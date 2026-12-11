module

public import Cantor.InverseSpectral.InfiniteAbel.ActualGreenReferenceData
public import Cantor.InverseSpectral.InfiniteAbel.NegativeBaseNormBound
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # The genuine Green-critical reference product

The references are all actual critical points of Green with pole -1.
Their proved full Widom sum and actual pole reciprocity give a normally
convergent logarithm series on the slit plane. This is the reference
factor in Yuditskii (2010), equation (1.7), after reciprocal coordinates.
No Hardy, gluing, character or reproducing assertion is included.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.Operators Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

def referenceGreenTerm (j : ℕ) (z : ℂ) : ℂ :=
  negativeBaseGreenLog d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos
    (by simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 (by norm_num))
    (d.greenReference hE hmin hU j)
    ((hmin.2 (d.enumeration j).left_mem).trans (d.greenReference_in_gap hE hmin hU j).1.le) z

def referenceGreenLog (z : ℂ) : ℂ := ∑'j,d.referenceGreenTerm hE hmin hU j z

theorem exists_uniform_referenceGreen_majorant {K : Set ℂ}
    (hK : IsCompact K) (hsub : K⊆(realRay 0)ᶜ) :
    ∃m : ℕ→ℝ,Summable m ∧ (∀j,0≤m j) ∧
      ∀j : ℕ,∀z∈K,‖d.referenceGreenTerm hE hmin hU j z‖≤m j := by
  have hden0 : ENNReal.ofReal d.densityConstant≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 (by norm_num)
  obtain ⟨C,hC,hb⟩ := exists_compact_negativeBaseGreenLog_bound d.enumeration d.original d.labels
    d.original_left d.original_right hE hmin hU d.densityConstant_pos hden0 hK hsub
  refine ⟨fun j=>C*originalDenjoyGreen d.original (-1) (d.greenReference hE hmin hU j : ℂ),
    (d.summable_greenReference_values hE hmin hU).mul_left C,?_,?_⟩
  · intro j
    exact mul_nonneg hC (originalDenjoyGreen_nonneg d.enumeration d.original d.labels
      d.original_left d.original_right hE hmin d.densityConstant_pos hden0 (-1) _)
  · intro j z hz
    have hc := d.greenReference_in_gap hE hmin hU j
    have hcΩ : (d.greenReference hE hmin hU j : ℂ)∈(realCarrier E)ᶜ :=
      fun h=>(d.enumeration j).not_mem hc h.2
    have hmΩ : ((-1 : ℝ) : ℂ)∈(realCarrier E)ᶜ := by
      intro h
      have h0 := hmin.2 h.2
      norm_num at h0
    have hs := originalDenjoyGreen_symm d.enumeration d.original d.labels d.original_left d.original_right
      hE hmin hU d.densityConstant_pos hden0 hcΩ hmΩ
    have hs' : originalDenjoyGreen d.original (d.greenReference hE hmin hU j) (-1)=
        originalDenjoyGreen d.original (-1) (d.greenReference hE hmin hU j : ℂ) := by
      simpa only [ofReal_neg,ofReal_one] using hs
    unfold referenceGreenTerm
    exact (hb _ _ z hz).trans_eq (congrArg (fun t : ℝ=>C*t) hs')

theorem summable_referenceGreenTerm {z : ℂ} (hz : z∉realRay 0) :
    Summable (fun j=>d.referenceGreenTerm hE hmin hU j z) := by
  obtain ⟨m,hm,_,hb⟩ := d.exists_uniform_referenceGreen_majorant hE hmin hU
    (isCompact_singleton : IsCompact ({z}:Set ℂ)) (by intro w hw;exact hw ▸ hz)
  exact hm.of_norm_bounded (fun j=>hb j z (by simp))

theorem hasSumUniformlyOn_referenceGreenLog {K : Set ℂ}
    (hK : IsCompact K) (hsub : K⊆(realRay 0)ᶜ) :
    HasSumUniformlyOn (fun j z=>d.referenceGreenTerm hE hmin hU j z)
      (d.referenceGreenLog hE hmin hU) K := by
  obtain ⟨m,hm,_,hb⟩ := d.exists_uniform_referenceGreen_majorant hE hmin hU hK hsub
  exact HasSumUniformlyOn.of_norm_le_summable hm hb

theorem analyticOnNhd_referenceGreenLog :
    AnalyticOnNhd ℂ (d.referenceGreenLog hE hmin hU) (realRay 0)ᶜ := by
  have ho : IsOpen (realRay 0)ᶜ := (isClosed_realRay 0).isOpen_compl
  have ht (j : ℕ) : DifferentiableOn ℂ (d.referenceGreenTerm hE hmin hU j) (realRay 0)ᶜ :=
    (negativeBaseGreenLog_spec d.enumeration d.original d.labels d.original_left d.original_right
      hE hmin hU d.densityConstant_pos _ _ _).1.differentiableOn
  have hc : TendstoLocallyUniformlyOn
      (fun S : Finset ℕ=>fun z=>∑j∈S,d.referenceGreenTerm hE hmin hU j z)
      (d.referenceGreenLog hE hmin hU) atTop (realRay 0)ᶜ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact ho]
    intro K hsub hK
    obtain ⟨m,hm,_,hb⟩ := d.exists_uniform_referenceGreen_majorant hE hmin hU hK hsub
    exact tendstoUniformlyOn_tsum hm hb
  exact (hc.differentiableOn (Eventually.of_forall
    (fun S : Finset ℕ=>DifferentiableOn.fun_sum (fun j _=>ht j))) ho).analyticOnNhd ho

def referenceGreenProduct (z : ℂ) : ℂ := Complex.exp (d.referenceGreenLog hE hmin hU z)

theorem hasProd_referenceGreenProduct {z : ℂ} (hz : z∉realRay 0) :
    HasProd (fun j=>Complex.exp (d.referenceGreenTerm hE hmin hU j z))
      (d.referenceGreenProduct hE hmin hU z) := by
  have hs := d.summable_referenceGreenTerm hE hmin hU hz
  have ht := (Complex.continuous_exp.tendsto (∑'j,d.referenceGreenTerm hE hmin hU j z)).comp hs.hasSum
  unfold HasProd referenceGreenProduct
  convert! ht using 1
  funext S
  exact (Complex.exp_sum S (fun j=>d.referenceGreenTerm hE hmin hU j z)).symm

#print axioms exists_uniform_referenceGreen_majorant
#print axioms summable_referenceGreenTerm
#print axioms hasSumUniformlyOn_referenceGreenLog
#print axioms analyticOnNhd_referenceGreenLog
#print axioms hasProd_referenceGreenProduct

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
