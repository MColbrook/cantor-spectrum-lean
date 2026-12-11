module

public import Cantor.Covers
public import Cantor.CoverAsymptotics.RationalTargets
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # The paper's separate compact null-set construction

This verifies the expository claim preceding Theorem 3.1. Every compact
null D admits a compact B of arbitrarily large measure in the unit
interval for which the whole sum D+B is nowhere dense. No logarithmic
cover or homogeneity premise is used. Homogeneity of B is not asserted.

The proof reuses canonical countable null unions and outer regularity,
and the project's checked translation-nullity lemma, with attribution.
-/

@[expose] public noncomputable section

namespace Cantor

open Set MeasureTheory Metric
open scoped Topology Pointwise ENNReal

theorem exists_large_compact_nowhereDense_sum_of_null {D : Set ℝ}
    (hD : IsCompact D) (hnull : volume D=0) {gamma : ℝ}
    (hgamma : 0<gamma) (hgamma1 : gamma<1) :
    ∃B : Set ℝ, B.Nonempty ∧ IsCompact B ∧ B⊆Icc 0 1 ∧
      ENNReal.ofReal (1-gamma)<volume B ∧ IsNowhereDense (D+B) := by
  let A : Set ℝ := ⋃q : ℚ,(-D)+{(q : ℝ)}
  have hneg : volume (-D)=0 := by rw [Measure.measure_neg,hnull]
  have hA : volume A=0 := by
    exact measure_iUnion_null (fun q : ℚ=>volume_add_singleton_eq_zero hneg (q : ℝ))
  obtain ⟨U,hAU,hUo,hUm⟩ := A.exists_isOpen_lt_of_lt (μ := volume) (ENNReal.ofReal gamma)
    (by rw [hA];exact ENNReal.ofReal_pos.mpr hgamma)
  let B : Set ℝ := Icc 0 1\U
  have hBsub : B⊆Icc 0 1 := sdiff_subset
  have hBc : IsCompact B := isCompact_Icc.inter_right hUo.isClosed_compl
  have hBfin : volume B≠∞ := ne_top_of_le_ne_top (by simp) (measure_mono hBsub)
  have hUfin : volume U≠∞ := (hUm.trans_le le_top).ne
  have hIntfin : volume (Icc (0 : ℝ) 1∩U)≠∞ :=
    ne_top_of_le_ne_top hUfin (measure_mono inter_subset_right)
  have hUreal : (volume U).toReal<gamma := by
    have h := (ENNReal.toReal_lt_toReal hUfin ENNReal.ofReal_ne_top).mpr hUm
    simpa only [ENNReal.toReal_ofReal hgamma.le] using h
  have hsum := congrArg ENNReal.toReal
    (measure_sdiff_add_inter (μ := volume) (Icc (0 : ℝ) 1) hUo.measurableSet)
  rw [ENNReal.toReal_add hBfin hIntfin] at hsum
  have hIreal : (volume (Icc (0 : ℝ) 1∩U)).toReal≤(volume U).toReal :=
    (ENNReal.toReal_le_toReal hIntfin hUfin).mpr (measure_mono inter_subset_right)
  have hBm : ENNReal.ofReal (1-gamma)<volume B := by
    apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hBfin).mp
    rw [ENNReal.toReal_ofReal (by linarith : 0≤1-gamma)]
    norm_num only [Real.volume_Icc,sub_zero,ENNReal.ofReal_one,ENNReal.toReal_one] at hsum
    change (volume B).toReal+_=1 at hsum
    linarith
  have hBn : B.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,measure_empty] at hBm
    exact not_lt_of_ge zero_le hBm
  have hNoRat (q : ℚ) : (q : ℝ)∉D+B := by
    rintro ⟨d,hd,b,hb,hdb⟩
    apply hb.2
    apply hAU
    apply mem_iUnion.mpr
    refine ⟨q,-d,?_,(q : ℝ),by simp,?_⟩
    · change - -d∈D
      simpa only [neg_neg] using hd
    · linarith
  have hclosed : IsClosed (D+B) := (hD.add hBc).isClosed
  refine ⟨B,hBn,hBc,hBsub,hBm,?_⟩
  rw [IsNowhereDense,hclosed.closure_eq]
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨q,hqleft,hqright⟩ := exists_rat_btwn (by linarith : x-r<x+r)
  have hq : (q : ℝ)∈ball x r := by
    rw [mem_ball,Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  exact hNoRat q (interior_subset (hball hq))

#print axioms exists_large_compact_nowhereDense_sum_of_null

end Cantor
