module

public import Cantor.InverseSpectral.InfiniteAbel.CompactInverse.VariableTraceMass
public import Cantor.InverseSpectral.InfiniteAbel.ExtendedFiniteCoordinates

/-! # Small moving gap tails from the actual total physical budget

Convergence of every retained physical width and a common bound by the
sum of the original widths force all unretained widths to be uniformly
small. Together with endpoint convergence this gives actual spectral-set
approximation. No uniform homogeneity of the moving finite sets is used.
-/

@[expose] public section

namespace Cantor.InverseSpectral.InfiniteAbel

open Filter Metric Set
open scoped Topology BigOperators

theorem exists_eventually_small_gap_tail
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (gap : ℕ → ℝ) (width : ℕ → ℕ → ℝ)
    (hs : Summable gap) (hw0 : ∀ n j, 0 ≤ width n j)
    (hwidth : ∀ j, Tendsto (fun n => width n j) atTop (𝓝 (gap j)))
    (htotal : ∀ n, ∑ j ∈ Finset.range (N n), width n j ≤ ∑' j, gap j)
    {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ J : ℕ, ∀ᶠ n in atTop, J ≤ N n ∧ ∀ j : ℕ, J ≤ j → j < N n → width n j < epsilon := by
  have htail : ∀ᶠ J in atTop, (∑' j, gap (j+J)) < epsilon/2 :=
    (tendsto_order.mp (tendsto_sum_nat_add gap)).2 _ (half_pos he)
  obtain ⟨J, hJ⟩ := htail.exists
  have hpref : Tendsto (fun n => ∑ j ∈ Finset.range J, width n j) atTop
      (𝓝 (∑ j ∈ Finset.range J, gap j)) := tendsto_finsetSum _ (fun j _ => hwidth j)
  have hmass : ∀ᶠ n in atTop, (∑' j, gap j)-(∑ j ∈ Finset.range J, width n j) < epsilon := by
    have heq : (∑' j, gap j)-(∑ j ∈ Finset.range J, gap j) = ∑' j, gap (j+J) := by
      have h := hs.sum_add_tsum_nat_add J
      linarith
    have ht : Tendsto (fun n => (∑' j, gap j)-(∑ j ∈ Finset.range J, width n j)) atTop
        (𝓝 (∑' j, gap (j+J))) := by simpa only [heq] using hpref.const_sub (∑' j, gap j)
    exact ht.eventually (gt_mem_nhds (hJ.trans (half_lt_self he)))
  refine ⟨J, ?_⟩
  filter_upwards [hN.eventually (eventually_ge_atTop J), hmass] with n hn hm
  refine ⟨hn, fun j hj hjN => ?_⟩
  have hjnot : j ∉ Finset.range J := by simpa using not_lt.mpr hj
  have hsub : insert j (Finset.range J) ⊆ Finset.range (N n) := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Finset.mem_range.mpr hjN
    · exact Finset.range_mono hn hk
  have hb := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hw0 n k)
  rw [Finset.sum_insert hjnot] at hb
  linarith [htotal n]

theorem eventually_approximate_of_gap_budget
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (a b : ℕ → ℕ → ℝ) (A B : ℕ → ℝ) (S : ℕ → Set ℝ) (E : Set ℝ)
    (hE0 : ∀ x ∈ E, 0 ≤ x)
    (hgap : ∀ x ∈ E, ∀ j, x ≤ A j ∨ B j ≤ x)
    (hs : Summable (fun j => B j-A j))
    (hab : ∀ n j, a n j ≤ b n j)
    (ha : ∀ j, Tendsto (fun n => a n j) atTop (𝓝 (A j)))
    (hb : ∀ j, Tendsto (fun n => b n j) atTop (𝓝 (B j)))
    (htotal : ∀ n, ∑ j ∈ Finset.range (N n), (b n j-a n j) ≤ ∑' j, (B j-A j))
    (hends : ∀ n j, j<N n → a n j ∈ S n ∧ b n j ∈ S n)
    (hnot : ∀ n x, 0 ≤ x → x ∉ S n → ∃ j<N n, x ∈ Ioo (a n j) (b n j)) :
    ∀ x ∈ E, ∀ r>0, ∀ᶠ n in atTop, ∃ y∈S n, |y-x|<r := by
  intro x hx r hr
  obtain ⟨J, htail⟩ := exists_eventually_small_gap_tail N hN (fun j => B j-A j)
    (fun n j => b n j-a n j) hs (fun n j => sub_nonneg.mpr (hab n j))
    (fun j => (hb j).sub (ha j)) htotal hr
  have hnear : ∀ᶠ n in atTop, ∀ j ∈ Finset.range J,
      |a n j-A j|<r ∧ |b n j-B j|<r := by
    apply (Filter.eventually_all_finset (Finset.range J)).mpr
    intro j _
    have hl := (ha j).eventually (ball_mem_nhds (A j) hr)
    have hu := (hb j).eventually (ball_mem_nhds (B j) hr)
    simpa only [mem_ball, Real.dist_eq] using hl.and hu
  filter_upwards [htail, hnear] with n ht hn
  by_cases hxS : x ∈ S n
  · exact ⟨x, hxS, by simpa using hr⟩
  obtain ⟨j, hj, hxj⟩ := hnot n x (hE0 x hx) hxS
  by_cases hjJ : j<J
  · obtain ⟨hl, hu⟩ := hn j (Finset.mem_range.mpr hjJ)
    rcases hgap x hx j with hxa | hbx
    · refine ⟨a n j, (hends n j hj).1, ?_⟩
      rw [abs_of_neg (sub_neg.mpr hxj.1)]
      linarith [(abs_lt.mp hl).1]
    · refine ⟨b n j, (hends n j hj).2, ?_⟩
      rw [abs_of_pos (sub_pos.mpr hxj.2)]
      linarith [(abs_lt.mp hu).2]
  · refine ⟨a n j, (hends n j hj).1, ?_⟩
    have hsmall := ht.2 j (le_of_not_gt hjJ) hj
    rw [abs_of_neg (sub_neg.mpr hxj.1)]
    linarith [hxj.2]

#print axioms exists_eventually_small_gap_tail
#print axioms eventually_approximate_of_gap_budget

end Cantor.InverseSpectral.InfiniteAbel
