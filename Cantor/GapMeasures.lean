module

public import Cantor.Merging.Interval
public import Cantor.Geometry
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Tactic.GCongr

/-!
# Measure estimates for the recursive gaps

These lemmas use actual Lebesgue measure and the actual bounded open intervals
of the construction. They are the measure and separation steps in the proof
of Theorem 3.1; no existence conclusion about its eventual Cantor set is assumed.
-/

@[expose] public section

namespace Cantor

open Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal NNReal
open Merging

/-- The part of a centered interval outside [0,1] has length at most its radius
when its center belongs to [0,1] and its radius is at most one half. -/
theorem volume_outside_unit_interval {x r : ℝ} (hx : x ∈ Icc 0 1)
    (_hr : 0 < r) (hrhalf : r ≤ 1/2) :
    volume (Ioo (x-r) (x+r) \ Icc 0 1) ≤ ENNReal.ofReal r := by
  by_cases hright : x+r ≤ 1
  · have hsub : Ioo (x-r) (x+r) \ Icc 0 1 ⊆ Ioo (x-r) 0 := by
      intro y hy
      refine ⟨hy.1.1, ?_⟩
      by_contra h
      exact hy.2 ⟨by linarith, by linarith [hy.1.2]⟩
    calc
      volume (Ioo (x-r) (x+r) \ Icc 0 1) ≤ volume (Ioo (x-r) 0) := measure_mono hsub
      _ = ENNReal.ofReal (0-(x-r)) := Real.volume_Ioo
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by linarith [hx.1])
  · have hleft : 0 ≤ x-r := by linarith
    have hsub : Ioo (x-r) (x+r) \ Icc 0 1 ⊆ Ioo 1 (x+r) := by
      intro y hy
      refine ⟨?_, hy.1.2⟩
      by_contra h
      exact hy.2 ⟨by linarith [hy.1.1], by linarith⟩
    calc
      volume (Ioo (x-r) (x+r) \ Icc 0 1) ≤ volume (Ioo 1 (x+r)) := measure_mono hsub
      _ = ENNReal.ofReal (x+r-1) := Real.volume_Ioo
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by linarith [hx.2])

/-- A gap avoiding the center removes at most one radius from its centered
open interval, including when the gap extends beyond that interval. -/
theorem volume_inter_gap_le_radius {I : Merging.Interval} {x r : ℝ}
    (_hr : 0 < r) (hx : x ∉ I.carrier) :
    volume (Ioo (x-r) (x+r) ∩ I.carrier) ≤ ENNReal.ofReal r := by
  by_cases hleft : x ≤ I.left
  · have hsub : Ioo (x-r) (x+r) ∩ I.carrier ⊆ Ioo x (x+r) := by
      intro y hy
      exact ⟨by linarith [hy.2.1], hy.1.2⟩
    calc
      volume (Ioo (x-r) (x+r) ∩ I.carrier) ≤ volume (Ioo x (x+r)) := measure_mono hsub
      _ = ENNReal.ofReal r := by rw [Real.volume_Ioo]; congr 1; ring
  · have hright : I.right ≤ x := by
      by_contra h
      exact hx ⟨by linarith, by linarith⟩
    have hsub : Ioo (x-r) (x+r) ∩ I.carrier ⊆ Ioo (x-r) x := by
      intro y hy
      exact ⟨hy.1.1, by linarith [hy.2.2]⟩
    calc
      volume (Ioo (x-r) (x+r) ∩ I.carrier) ≤ volume (Ioo (x-r) x) := measure_mono hsub
      _ = ENNReal.ofReal r := by rw [Real.volume_Ioo]; congr 1; ring

/-- Countable subadditivity, organized by the finite stages of a construction. -/
theorem volume_staged_union_le {ι : Type*} (G : ℕ → Finset ι)
    (A : ℕ → ι → Set ℝ) :
    volume (⋃ n, ⋃ i ∈ G n, A n i) ≤ ∑' n, ∑ i ∈ G n, volume (A n i) := by
  calc
    volume (⋃ n, ⋃ i ∈ G n, A n i) ≤ ∑' n, volume (⋃ i ∈ G n, A n i) :=
      measure_iUnion_le _
    _ ≤ ∑' n, ∑ i ∈ G n, volume (A n i) :=
      ENNReal.tsum_le_tsum (fun n => measure_biUnion_finset_le _ _)

/-- A uniform bound at each finite stage gives its count times that bound. -/
theorem volume_staged_union_le_count {ι : Type*} (G : ℕ → Finset ι)
    (A : ℕ → ι → Set ℝ) (q : ℕ → ℝ≥0∞)
    (hA : ∀ n i, i ∈ G n → volume (A n i) ≤ q n) :
    volume (⋃ n, ⋃ i ∈ G n, A n i) ≤ ∑' n, (G n).card * q n := by
  apply (volume_staged_union_le G A).trans
  apply ENNReal.tsum_le_tsum
  intro n
  calc
    ∑ i ∈ G n, volume (A n i) ≤ ∑ _i ∈ G n, q n := Finset.sum_le_sum (hA n)
    _ = (G n).card * q n := by simp [nsmul_eq_mul]

/-- One exceptional interval can cost a full radius, while every other gap
uses the per-stage small-gap bound. This is used with the first stage meeting
the local interval and a longest gap in that stage. -/
theorem volume_staged_union_except_le {ι : Type*} (G : ℕ → Finset ι)
    (A : ℕ → ι → Set ℝ) (q : ℕ → ℝ≥0∞) (n₀ : ℕ) (i₀ : ι) (R : ℝ≥0∞)
    (hbig : volume (A n₀ i₀) ≤ R)
    (hsmall : ∀ n i, i ∈ G n → (n ≠ n₀ ∨ i ≠ i₀) → volume (A n i) ≤ q n) :
    volume (⋃ n, ⋃ i ∈ G n, A n i) ≤ R + ∑' n, (G n).card * q n := by
  classical
  let H : ℕ → Finset ι := fun n => (G n).filter (fun i => n ≠ n₀ ∨ i ≠ i₀)
  have hsub : (⋃ n, ⋃ i ∈ G n, A n i) ⊆ A n₀ i₀ ∪ ⋃ n, ⋃ i ∈ H n, A n i := by
    intro x hx
    obtain ⟨n, hx⟩ := mem_iUnion.mp hx
    obtain ⟨i, hx⟩ := mem_iUnion.mp hx
    obtain ⟨hi, hx⟩ := mem_iUnion.mp hx
    by_cases hn : n = n₀
    · subst n
      by_cases hi0 : i = i₀
      · subst i
        exact Or.inl hx
      · right
        exact mem_iUnion.mpr ⟨n₀, mem_iUnion.mpr ⟨i, mem_iUnion.mpr
          ⟨Finset.mem_filter.mpr ⟨hi, Or.inr hi0⟩, hx⟩⟩⟩
    · right
      exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨i, mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨hi, Or.inl hn⟩, hx⟩⟩⟩
  have hH : volume (⋃ n, ⋃ i ∈ H n, A n i) ≤ ∑' n, (G n).card * q n := by
    apply (volume_staged_union_le_count H A q (by
      intro n i hi
      exact hsmall n i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)).trans
    apply ENNReal.tsum_le_tsum
    intro n
    have hc : (H n).card ≤ (G n).card := Finset.card_filter_le _ _
    gcongr
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hbig hH))

/-- Positive uniform separation between a compact set and finitely many
disjoint endpoints. The bound is expressed with ordinary real distance. -/
theorem exists_positive_endpoint_distance {T : Set ℝ} (hT : IsCompact T)
    (P : Finset ℝ) (hdisj : Disjoint T (P : Set ℝ)) :
    ∃ h : ℝ, 0 < h ∧ ∀ t ∈ T, ∀ p ∈ P, h < dist t p := by
  obtain ⟨h, hh, hdist⟩ := Metric.exists_pos_forall_lt_edist hT P.finite_toSet.isClosed hdisj
  refine ⟨h, hh, ?_⟩
  intro t ht p hp
  have hd := hdist t ht p hp
  rw [edist_dist] at hd
  have hd' := (ENNReal.toReal_lt_toReal (by simp) (by simp)).mpr hd
  simpa using hd'

end Cantor
