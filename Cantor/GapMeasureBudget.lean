module

public import Cantor.GapHomogeneity
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The actual total length and density budgets of the constructed gaps -/

@[expose] public section

namespace Cantor

open Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal NNReal
open Merging

/-- The positive dyadic budgets used for stage deletion have total gamma. -/
theorem dyadic_deletion_hasSum (gamma : ℝ) :
    HasSum (fun n : ℕ => gamma/(2:ℝ)^(n+1)) gamma := by
  have h := stage_ratio_hasSum.mul_left (16*gamma)
  convert h using 1
  · funext n
    simp only [pow_add]
    norm_num
    ring
  · ring

namespace SeparatedGapSequence

/-- The stage ratio bound follows from the actual selected cover count m.
The number of surviving merged gaps can only be smaller than that count. -/
theorem density_budget_of_counts (S : SeparatedGapSequence) (m : ℕ → ℕ)
    (hm : ∀ n, 1 ≤ m n) (hcard : ∀ n, (S.gaps n).card ≤ m n)
    (htau : ∀ n, S.tau n=(2:ℝ)^(n+5)*m n) :
    (∑' n, ENNReal.ofReal (((S.gaps n).card:ℝ)/S.tau n)) ≤ ENNReal.ofReal (1/16:ℝ) := by
  have hb (n : ℕ) : ((S.gaps n).card:ℝ)/S.tau n ≤ 1/(2:ℝ)^(n+5) := by
    have hmpos : (0:ℝ)<m n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0<1) (hm n))
    calc
      ((S.gaps n).card:ℝ)/S.tau n ≤ (m n:ℝ)/S.tau n :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard n) (S.tau_pos n).le
      _ = 1/(2:ℝ)^(n+5) := by
        rw [htau n]
        exact stage_ratio (ne_of_gt hmpos) n
  calc
    (∑' n, ENNReal.ofReal (((S.gaps n).card:ℝ)/S.tau n)) ≤
        ∑' n, ENNReal.ofReal (1/(2:ℝ)^(n+5)) :=
      ENNReal.tsum_le_tsum (fun n => ENNReal.ofReal_le_ofReal (hb n))
    _ = ENNReal.ofReal (1/16:ℝ) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (by intro n; positivity) stage_ratio_hasSum.summable,
        stage_ratio_tsum]

/-- Strict stage length budgets give a strict bound on the total removed
measure. A strict term is retained rather than lost in passage to the limit. -/
theorem removed_measure_lt (S : SeparatedGapSequence) {gamma : ℝ} (hgamma : 0<gamma)
    (hlen : ∀ n, (∑ I ∈ S.gaps n, I.length) < gamma/(2:ℝ)^(n+1)) :
    volume S.removed < ENNReal.ofReal gamma := by
  let f : ℕ → ℝ := fun n => ∑ I ∈ S.gaps n, I.length
  have hf : ∀ n, 0 ≤ f n := fun n => Finset.sum_nonneg (fun I _ => I.length_nonneg)
  have hb := dyadic_deletion_hasSum gamma
  have hfsum : Summable f := Summable.of_nonneg_of_le hf (fun n => (hlen n).le) hb.summable
  have hstrict : (∑' n, f n) < gamma := by
    have hs := Summable.tsum_lt_tsum_of_nonneg hf (fun n => (hlen n).le) (hlen 0) hb.summable
    simpa only [hb.tsum_eq] using hs
  calc
    volume S.removed ≤ ∑' n, ∑ I ∈ S.gaps n, volume I.carrier :=
      Cantor.volume_staged_union_le S.gaps (fun _ I => I.carrier)
    _ = ∑' n, ENNReal.ofReal (f n) := by
      apply tsum_congr
      intro n
      simp_rw [Merging.Interval.volume_carrier]
      exact (ENNReal.ofReal_sum_of_nonneg (fun I _ => I.length_nonneg)).symm
    _ = ENNReal.ofReal (∑' n, f n) := (ENNReal.ofReal_tsum_of_nonneg hf hfsum).symm
    _ < ENNReal.ofReal gamma := (ENNReal.ofReal_lt_ofReal_iff hgamma).mpr hstrict

/-- The actual compact remainder has measure strictly above 1-gamma. -/
theorem remainder_measure_gt (S : SeparatedGapSequence) {gamma : ℝ}
    (hgamma : 0<gamma) (hgamma1 : gamma<1)
    (hlen : ∀ n, (∑ I ∈ S.gaps n, I.length) < gamma/(2:ℝ)^(n+1)) :
    ENNReal.ofReal (1-gamma) < volume S.remainder := by
  have hremoved := S.removed_measure_lt hgamma hlen
  have hBfin : volume S.remainder ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (measure_mono (show S.remainder ⊆ Icc (0:ℝ) 1 from sdiff_subset))
  have hUfin : volume (Icc (0:ℝ) 1 ∩ S.removed) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (measure_mono inter_subset_left)
  have hUint : volume (Icc (0:ℝ) 1 ∩ S.removed) < ENNReal.ofReal gamma :=
    (measure_mono inter_subset_right).trans_lt hremoved
  have hUreal := (ENNReal.toReal_lt_toReal hUfin ENNReal.ofReal_ne_top).mpr hUint
  rw [ENNReal.toReal_ofReal hgamma.le] at hUreal
  have hsum := congrArg ENNReal.toReal (measure_sdiff_add_inter (μ := volume)
    (Icc (0:ℝ) 1) S.isOpen_removed.measurableSet)
  change (volume S.remainder + volume (Icc (0:ℝ) 1 ∩ S.removed)).toReal = _ at hsum
  rw [ENNReal.toReal_add hBfin hUfin] at hsum
  norm_num at hsum
  have hBreal : 1-gamma < (volume S.remainder).toReal := by linarith
  have hBpos : 0 < (volume S.remainder).toReal := (sub_pos.mpr hgamma1).trans hBreal
  have h := (ENNReal.ofReal_lt_ofReal_iff hBpos).mpr hBreal
  rwa [ENNReal.ofReal_toReal hBfin] at h

end SeparatedGapSequence

end Cantor
