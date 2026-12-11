module

public import Cantor.InverseSpectral.DirectCauchy.GapDivisorIteration.FromGaps

/-! # Actual separation and positivity of other divisor-gap factors -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.DirectCauchy

open Set

theorem disjoint_nonempty_open_intervals_order {a b c d : ℝ}
    (hab : a<b) (hcd : c<d) (hd : Disjoint (Ioo a b) (Ioo c d)) :
    b≤c ∨ d≤a := by
  by_contra hn
  push_neg at hn
  have hlo : max a c<min b d := lt_min
    (max_lt_iff.mpr ⟨hab,hn.1⟩) (max_lt_iff.mpr ⟨hn.2,hcd⟩)
  let t : ℝ := (max a c+min b d)/2
  have ht0 : max a c<t := by dsimp [t];linarith
  have ht1 : t<min b d := by dsimp [t];linarith
  exact Set.disjoint_left.mp hd
    ⟨(le_max_left _ _).trans_lt ht0,ht1.trans_le (min_le_left _ _)⟩
    ⟨(le_max_right _ _).trans_lt ht0,ht1.trans_le (min_le_right _ _)⟩

theorem other_gap_node_distance {a b c : ℕ→ℝ}
    (hd : Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (hc : ∀j,c j∈Ioo (a j) (b j)) {k n : ℕ} (hn : n≠k)
    {t p : ℝ} (ht : t∈Ioo (a k) (b k)) (hp : p∈Icc (a n) (b n)) :
    min (t-a k) (b k-t)≤|t-p| := by
  rcases disjoint_nonempty_open_intervals_order (lt_trans (hc n).1 (hc n).2)
    (lt_trans (hc k).1 (hc k).2) (hd hn) with hleft|hright
  · have hpt : p<t := hp.2.trans_lt (hleft.trans_lt ht.1)
    rw [abs_of_pos (sub_pos.mpr hpt)]
    exact (min_le_left _ _).trans (by linarith [hp.2])
  · have htp : t<p := ht.2.trans_le (hright.trans hp.1)
    rw [abs_of_neg (sub_neg.mpr htp)]
    exact (min_le_right _ _).trans (by linarith [hp.1])

theorem other_gap_real_factor_pos {a b c x : ℕ→ℝ}
    (hd : Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (hc : ∀j,c j∈Ioo (a j) (b j)) (hx : ∀j,x j∈Icc (a j) (b j))
    {k n : ℕ} (hn : n≠k) {t : ℝ} (ht : t∈Ioo (a k) (b k)) :
    0<(t-x n)/(t-c n) := by
  rcases disjoint_nonempty_open_intervals_order (lt_trans (hc n).1 (hc n).2)
    (lt_trans (hc k).1 (hc k).2) (hd hn) with hleft|hright
  · exact div_pos (by linarith [(hx n).2,ht.1]) (by linarith [(hc n).2,ht.1])
  · exact div_pos_of_neg_of_neg (by linarith [(hx n).1,ht.2]) (by linarith [(hc n).1,ht.2])

#print axioms disjoint_nonempty_open_intervals_order
#print axioms other_gap_node_distance
#print axioms other_gap_real_factor_pos

end Cantor.InverseSpectral.DirectCauchy
