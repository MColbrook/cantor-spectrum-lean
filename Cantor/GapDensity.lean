module

public import Cantor.GapMeasures
public import Cantor.Constants
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Homogeneity of the recursively separated gaps

This is the quantitative local-density argument of Theorem 3.1. All gaps are
actual bounded open intervals. Separation is supplied by the finite-stage
construction, not by a new assumption in the final geometric theorem.
-/

@[expose] public section

namespace Cantor

open Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal NNReal
open Merging

/-- The exact separation invariants maintained by the finite-stage construction. -/
structure SeparatedGapSequence where
  gaps : ℕ → Finset Merging.Interval
  tau : ℕ → ℝ
  tau_pos : ∀ n, 0 < tau n
  left_buffer : ∀ n I, I ∈ gaps n → tau n * I.length ≤ I.left
  right_buffer : ∀ n I, I ∈ gaps n → tau n * I.length ≤ 1-I.right
  same_stage : ∀ n I, I ∈ gaps n → ∀ J, J ∈ gaps n → I ≠ J →
    tau n * min I.length J.length ≤ I.gap J
  earlier_stage : ∀ n k, k < n → ∀ I, I ∈ gaps n → ∀ J, J ∈ gaps k →
    tau n * I.length ≤ I.gap J

namespace SeparatedGapSequence

noncomputable def removed (S : SeparatedGapSequence) : Set ℝ :=
  ⋃ n, ⋃ I ∈ S.gaps n, I.carrier

noncomputable def remainder (S : SeparatedGapSequence) : Set ℝ :=
  Icc 0 1 \ S.removed

theorem inside (S : SeparatedGapSequence) {n : ℕ} {I : Merging.Interval}
    (hI : I ∈ S.gaps n) : 0 < I.left ∧ I.right < 1 := by
  have hp := mul_pos (S.tau_pos n) I.length_pos
  constructor
  · exact hp.trans_le (S.left_buffer n I hI)
  · linarith [S.right_buffer n I hI]

theorem isOpen_removed (S : SeparatedGapSequence) : IsOpen S.removed :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo

theorem isCompact_remainder (S : SeparatedGapSequence) : IsCompact S.remainder := by
  change IsCompact (Icc (0:ℝ) 1 ∩ S.removedᶜ)
  exact isCompact_Icc.inter_right S.isOpen_removed.isClosed_compl

theorem zero_mem_remainder (S : SeparatedGapSequence) : (0:ℝ) ∈ S.remainder := by
  refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
  intro h
  obtain ⟨n, h⟩ := mem_iUnion.mp h
  obtain ⟨I, h⟩ := mem_iUnion.mp h
  obtain ⟨hI, h⟩ := mem_iUnion.mp h
  linarith [(S.inside hI).1, h.1]

theorem one_mem_remainder (S : SeparatedGapSequence) : (1:ℝ) ∈ S.remainder := by
  refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
  intro h
  obtain ⟨n, h⟩ := mem_iUnion.mp h
  obtain ⟨I, h⟩ := mem_iUnion.mp h
  obtain ⟨hI, h⟩ := mem_iUnion.mp h
  linarith [(S.inside hI).2, h.2]

theorem not_mem_gap (S : SeparatedGapSequence) {x : ℝ} (hx : x ∈ S.remainder)
    {n : ℕ} {I : Merging.Interval} (hI : I ∈ S.gaps n) : x ∉ I.carrier := by
  intro h
  exact hx.2 (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨I, mem_iUnion.mpr ⟨hI, h⟩⟩⟩)

theorem local_count_budget (S : SeparatedGapSequence)
    (hbudget : (∑' n, ENNReal.ofReal (((S.gaps n).card:ℝ)/S.tau n)) ≤
      ENNReal.ofReal (1/16:ℝ)) {r : ℝ} (hr : 0 < r) :
    (∑' n, ((S.gaps n).card:ℝ≥0∞) * ENNReal.ofReal (2*r/S.tau n)) ≤
      ENNReal.ofReal (r/8) := by
  have hterm (n : ℕ) : ((S.gaps n).card:ℝ≥0∞) * ENNReal.ofReal (2*r/S.tau n) =
      ENNReal.ofReal (2*r) * ENNReal.ofReal (((S.gaps n).card:ℝ)/S.tau n) := by
    calc
      ((S.gaps n).card:ℝ≥0∞) * ENNReal.ofReal (2*r/S.tau n) =
          ENNReal.ofReal (((S.gaps n).card:ℝ)*(2*r/S.tau n)) := by
            simp [ENNReal.ofReal_mul]
      _ = ENNReal.ofReal ((2*r)*(((S.gaps n).card:ℝ)/S.tau n)) := by congr 1; ring
      _ = _ := ENNReal.ofReal_mul (by positivity)
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left]
  calc
    ENNReal.ofReal (2*r) * ∑' n, ENNReal.ofReal (((S.gaps n).card:ℝ)/S.tau n) ≤
        ENNReal.ofReal (2*r)*ENNReal.ofReal (1/16:ℝ) := by gcongr
    _ = ENNReal.ofReal (r/8) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*r)]
      congr 1
      ring

/-- Any small gap whose separation bounds its length has the required local
measure estimate. -/
theorem local_gap_bound (S : SeparatedGapSequence) {x r : ℝ} {n : ℕ}
    {I : Merging.Interval} (hsmall : S.tau n*I.length ≤ 2*r) :
    volume (Ioo (x-r) (x+r) ∩ I.carrier) ≤ ENNReal.ofReal (2*r/S.tau n) := by
  calc
    volume (Ioo (x-r) (x+r) ∩ I.carrier) ≤ volume I.carrier :=
      measure_mono inter_subset_right
    _ = ENNReal.ofReal I.length := I.volume_carrier
    _ ≤ ENNReal.ofReal (2*r/S.tau n) := by
      apply ENNReal.ofReal_le_ofReal
      exact (le_div_iff₀ (S.tau_pos n)).mpr (by nlinarith)

/-- If the centered interval extends beyond [0,1], every bounded gap meeting
it is small, by its separation from the corresponding exterior interval. -/
theorem exterior_gap_bound (S : SeparatedGapSequence) {x r : ℝ}
    (hout : ¬ (0 ≤ x-r ∧ x+r ≤ 1)) {n : ℕ} {I : Merging.Interval}
    (hI : I ∈ S.gaps n)
    (hmeet : (I.carrier ∩ Ioo (x-r) (x+r)).Nonempty) : S.tau n*I.length ≤ 2*r := by
  obtain ⟨y, hyI, hy⟩ := hmeet
  by_cases hleft : 0 ≤ x-r
  · have hright : 1 < x+r := by
      by_contra h
      exact hout ⟨hleft, by linarith⟩
    linarith [S.right_buffer n I hI, hyI.2, hy.1]
  · linarith [S.left_buffer n I hI, hyI.1, hy.2]

/-- First-stage/longest-gap selection: apart from one gap, every local gap
has length at most 2r/tau(n). No measure estimate is assumed here. -/
theorem exists_dominant_gap (S : SeparatedGapSequence) {x r : ℝ}
    (hex : ∃ n, ∃ I ∈ S.gaps n, (I.carrier ∩ Ioo (x-r) (x+r)).Nonempty) :
    ∃ n₀, ∃ I₀ ∈ S.gaps n₀,
      (I₀.carrier ∩ Ioo (x-r) (x+r)).Nonempty ∧
      (∀ n I, I ∈ S.gaps n → (n ≠ n₀ ∨ I ≠ I₀) →
        (I.carrier ∩ Ioo (x-r) (x+r)).Nonempty → S.tau n*I.length ≤ 2*r) := by
  classical
  let n₀ := Nat.find hex
  have hn₀ : ∃ I ∈ S.gaps n₀, (I.carrier ∩ Ioo (x-r) (x+r)).Nonempty := Nat.find_spec hex
  let F := (S.gaps n₀).filter (fun I => (I.carrier ∩ Ioo (x-r) (x+r)).Nonempty)
  have hF : F.Nonempty := by
    obtain ⟨I, hI, hmeet⟩ := hn₀
    exact ⟨I, Finset.mem_filter.mpr ⟨hI, hmeet⟩⟩
  obtain ⟨I₀, hI₀, hmax⟩ := Finset.exists_max_image F Merging.Interval.length hF
  have hI₀g := (Finset.mem_filter.mp hI₀).1
  have hI₀meet := (Finset.mem_filter.mp hI₀).2
  refine ⟨n₀, I₀, hI₀g, hI₀meet, ?_⟩
  intro n I hI hne hmeet
  have hn : n₀ ≤ n := Nat.find_min' hex ⟨I, hI, hmeet⟩
  by_cases hn0 : n = n₀
  · subst n
    have hII₀ : I ≠ I₀ := hne.resolve_left (not_not.mpr rfl)
    have hlen : I.length ≤ I₀.length := hmax I (Finset.mem_filter.mpr ⟨hI, hmeet⟩)
    have hsep := S.same_stage n₀ I hI I₀ hI₀g hII₀
    rw [min_eq_left hlen] at hsep
    exact hsep.trans (Merging.Interval.gap_le_two_radius hmeet hI₀meet)
  · exact (S.earlier_stage n n₀ (lt_of_le_of_ne hn (Ne.symm hn0)) I hI I₀ hI₀g).trans
      (Merging.Interval.gap_le_two_radius hmeet hI₀meet)

end SeparatedGapSequence

/-- The local density follows from the quantitative bound on deleted mass.
Every extended-real to real conversion is on a finite centered interval. -/
theorem density_from_deleted_mass {B : Set ℝ} (hB : MeasurableSet B) {x r : ℝ}
    (hr : 0 < r)
    (hdel : volume (Ioo (x-r) (x+r) \ B) ≤ ENNReal.ofReal ((9/8:ℝ)*r)) :
    ENNReal.ofReal ((7/8:ℝ)*r) ≤ volume (B ∩ Ioo (x-r) (x+r)) := by
  have hIfin : volume (Ioo (x-r) (x+r)) ≠ ∞ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hBfin : volume (Ioo (x-r) (x+r) ∩ B) ≠ ∞ :=
    ne_top_of_le_ne_top hIfin (measure_mono inter_subset_left)
  have hDfin : volume (Ioo (x-r) (x+r) \ B) ≠ ∞ :=
    ne_top_of_le_ne_top hIfin (measure_mono sdiff_subset)
  have hsum := congrArg ENNReal.toReal (measure_inter_add_sdiff (μ := volume)
    (Ioo (x-r) (x+r)) hB)
  rw [ENNReal.toReal_add hBfin hDfin, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ (x+r)-(x-r))] at hsum
  have hdelreal := (ENNReal.toReal_le_toReal hDfin ENNReal.ofReal_ne_top).mpr hdel
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ (9/8:ℝ)*r)] at hdelreal
  have hreal : (7/8:ℝ)*r ≤ (volume (Ioo (x-r) (x+r) ∩ B)).toReal := by linarith
  have he := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_toReal hBfin] at he
  simpa [inter_comm] using he

end Cantor
