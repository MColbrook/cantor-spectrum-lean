module

public import Cantor.GapDensity

/-! # The full local-density estimate for separated recursive gaps -/

@[expose] public section

namespace Cantor.SeparatedGapSequence

open Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal NNReal
open Cantor.Merging

theorem local_inter_removed (S : SeparatedGapSequence) (I : Set ℝ) :
    I ∩ S.removed = ⋃ n, ⋃ J ∈ S.gaps n, I ∩ J.carrier := by
  simp only [removed, inter_iUnion]

/-- Small-radius density, including both interior and exterior cases and the
first-stage longest-gap argument. The series bound is discharged by the actual
stage parameters in the construction. -/
theorem local_density_small (S : SeparatedGapSequence)
    (hbudget : (∑' n, ENNReal.ofReal (((S.gaps n).card:ℝ)/S.tau n)) ≤
      ENNReal.ofReal (1/16:ℝ)) {x r : ℝ} (hx : x ∈ S.remainder)
    (hr : 0 < r) (hrhalf : r ≤ 1/2) :
    ENNReal.ofReal ((7/8:ℝ)*r) ≤ volume (S.remainder ∩ Ioo (x-r) (x+r)) := by
  classical
  let I := Ioo (x-r) (x+r)
  let q : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (2*r/S.tau n)
  have hcount := S.local_count_budget hbudget hr
  have hsum : ENNReal.ofReal r + ENNReal.ofReal (r/8) =
      ENNReal.ofReal ((9/8:ℝ)*r) := by
    rw [← ENNReal.ofReal_add hr.le (by positivity)]
    congr 1
    ring
  have hdel : volume (I \ S.remainder) ≤ ENNReal.ofReal ((9/8:ℝ)*r) := by
    by_cases hin : 0 ≤ x-r ∧ x+r ≤ 1
    · have hinside : I ⊆ Icc 0 1 := by
        intro y hy
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hsub : I \ S.remainder ⊆ I ∩ S.removed := by
        intro y hy
        refine ⟨hy.1, ?_⟩
        by_contra hnot
        exact hy.2 ⟨hinside hy.1, hnot⟩
      by_cases hex : ∃ n, ∃ J ∈ S.gaps n, (J.carrier ∩ I).Nonempty
      · obtain ⟨n₀, J₀, hJ₀, hmeet, hsmall⟩ := S.exists_dominant_gap hex
        have hbound : ∀ n J, J ∈ S.gaps n → (n ≠ n₀ ∨ J ≠ J₀) →
            volume (I ∩ J.carrier) ≤ q n := by
          intro n J hJ hne
          by_cases hm : (J.carrier ∩ I).Nonempty
          · exact S.local_gap_bound (hsmall n J hJ hne hm)
          · have he : I ∩ J.carrier = ∅ := by
              apply eq_empty_iff_forall_notMem.mpr
              intro y hy
              exact hm ⟨y, hy.2, hy.1⟩
            rw [he, measure_empty]
            exact zero_le
        calc
          volume (I \ S.remainder) ≤ volume (I ∩ S.removed) := measure_mono hsub
          _ = volume (⋃ n, ⋃ J ∈ S.gaps n, I ∩ J.carrier) :=
            congrArg volume (S.local_inter_removed I)
          _ ≤ ENNReal.ofReal r + ∑' n, ((S.gaps n).card:ℝ≥0∞)*q n :=
            Cantor.volume_staged_union_except_le S.gaps (fun _ J => I ∩ J.carrier) q n₀ J₀
              (ENNReal.ofReal r) (Cantor.volume_inter_gap_le_radius hr (S.not_mem_gap hx hJ₀)) hbound
          _ ≤ ENNReal.ofReal r + ENNReal.ofReal (r/8) := add_le_add le_rfl hcount
          _ = _ := hsum
      · have he : I ∩ S.removed = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro y hy
          obtain ⟨n, hy'⟩ := mem_iUnion.mp hy.2
          obtain ⟨J, hy'⟩ := mem_iUnion.mp hy'
          obtain ⟨hJ, hy'⟩ := mem_iUnion.mp hy'
          exact hex ⟨n, J, hJ, ⟨y, hy', hy.1⟩⟩
        calc
          volume (I \ S.remainder) ≤ volume (I ∩ S.removed) := measure_mono hsub
          _ = 0 := by rw [he, measure_empty]
          _ ≤ _ := zero_le
    · have hbound : ∀ n J, J ∈ S.gaps n → volume (I ∩ J.carrier) ≤ q n := by
        intro n J hJ
        by_cases hm : (J.carrier ∩ I).Nonempty
        · exact S.local_gap_bound (S.exterior_gap_bound hin hJ hm)
        · have he : I ∩ J.carrier = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro y hy
            exact hm ⟨y, hy.2, hy.1⟩
          rw [he, measure_empty]
          exact zero_le
      have hrem : volume (I ∩ S.removed) ≤ ENNReal.ofReal (r/8) := by
        rw [S.local_inter_removed I]
        exact (Cantor.volume_staged_union_le_count S.gaps (fun _ J => I ∩ J.carrier) q hbound).trans hcount
      have hsub : I \ S.remainder ⊆ (I \ Icc 0 1) ∪ (I ∩ S.removed) := by
        intro y hy
        by_cases hy01 : y ∈ Icc (0:ℝ) 1
        · right
          refine ⟨hy.1, ?_⟩
          by_contra hnot
          exact hy.2 ⟨hy01, hnot⟩
        · exact Or.inl ⟨hy.1, hy01⟩
      calc
        volume (I \ S.remainder) ≤ volume ((I \ Icc 0 1) ∪ (I ∩ S.removed)) := measure_mono hsub
        _ ≤ volume (I \ Icc 0 1) + volume (I ∩ S.removed) := measure_union_le _ _
        _ ≤ ENNReal.ofReal r + ENNReal.ofReal (r/8) :=
          add_le_add (Cantor.volume_outside_unit_interval hx.1 hr hrhalf) hrem
        _ = _ := hsum
  exact Cantor.density_from_deleted_mass S.isCompact_remainder.isClosed.measurableSet hr hdel

/-- Homogeneity at every radius up to one, with the paper's exact 7/16 constant. -/
theorem local_density (S : SeparatedGapSequence)
    (hbudget : (∑' n, ENNReal.ofReal (((S.gaps n).card:ℝ)/S.tau n)) ≤
      ENNReal.ofReal (1/16:ℝ)) :
    ∀ x ∈ S.remainder, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal ((7/16:ℝ)*r) ≤ volume (S.remainder ∩ Ioo (x-r) (x+r)) := by
  intro x hx r hr hr1
  by_cases hrhalf : r ≤ 1/2
  · exact (ENNReal.ofReal_le_ofReal (by nlinarith : (7/16:ℝ)*r ≤ (7/8:ℝ)*r)).trans
      (S.local_density_small hbudget hx hr hrhalf)
  · have hhalf := S.local_density_small hbudget hx (by norm_num : (0:ℝ)<1/2) le_rfl
    have hsub : S.remainder ∩ Ioo (x-1/2) (x+1/2) ⊆ S.remainder ∩ Ioo (x-r) (x+r) := by
      intro y hy
      exact ⟨hy.1, ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩⟩
    calc
      ENNReal.ofReal ((7/16:ℝ)*r) ≤ ENNReal.ofReal (7/16:ℝ) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = ENNReal.ofReal ((7/8:ℝ)*(1/2)) := by norm_num
      _ ≤ volume (S.remainder ∩ Ioo (x-1/2) (x+1/2)) := hhalf
      _ ≤ _ := measure_mono hsub

theorem perfect_remainder (S : SeparatedGapSequence)
    (hbudget : (∑' n, ENNReal.ofReal (((S.gaps n).card:ℝ)/S.tau n)) ≤
      ENNReal.ofReal (1/16:ℝ)) : Perfect S.remainder :=
  Cantor.perfect_of_local_density S.isCompact_remainder.isClosed (by norm_num) (S.local_density hbudget)

end Cantor.SeparatedGapSequence
