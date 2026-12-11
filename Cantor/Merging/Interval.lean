module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Bounded nonempty open intervals and their mutual distance

`Interval` records precisely two finite real endpoints in strict order. Its
carrier is the actual open interval. `gap` is the usual distance between the
two intervals, expressed using their endpoints. The pointwise distance and
local-intersection lemmas make this meaning explicit.
-/

public section

namespace Cantor.Merging

open Set MeasureTheory

/-- A bounded nonempty open interval of real numbers. -/
@[ext] structure Interval where
  left : ℝ
  right : ℝ
  proper : left < right

namespace Interval

@[expose] def carrier (I : Interval) : Set ℝ := Ioo I.left I.right

@[expose] def length (I : Interval) : ℝ := I.right-I.left

/-- The infimum of the distances between the two nonempty open intervals,
in its explicit endpoint form. -/
@[expose] def gap (I J : Interval) : ℝ :=
  max 0 (max (J.left-I.right) (I.left-J.right))

theorem length_pos (I : Interval) : 0 < I.length := sub_pos.mpr I.proper

theorem length_nonneg (I : Interval) : 0 ≤ I.length := I.length_pos.le

theorem nonempty (I : Interval) : I.carrier.Nonempty := by
  refine ⟨(I.left+I.right)/2, ?_, ?_⟩ <;> linarith [I.proper]

theorem volume_carrier (I : Interval) : volume I.carrier = ENNReal.ofReal I.length :=
  Real.volume_Ioo

theorem gap_nonneg (I J : Interval) : 0 ≤ I.gap J := le_max_left _ _

theorem gap_comm (I J : Interval) : I.gap J = J.gap I := by
  dsimp [gap]
  rw [max_comm (J.left-I.right)]

theorem left_sub_right_le_gap (I J : Interval) : I.left-J.right ≤ I.gap J :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem right_order_gap_le (I J : Interval) : J.left-I.right ≤ I.gap J :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem gap_self (I : Interval) : I.gap I = 0 := by
  dsimp [gap]
  rw [max_self, max_eq_left]
  exact sub_nonpos.mpr I.proper.le

/-- Every actual pointwise distance is at least the endpoint distance. -/
theorem gap_le_dist {I J : Interval} {x y : ℝ} (hx : x ∈ I.carrier)
    (hy : y ∈ J.carrier) : I.gap J ≤ dist x y := by
  rw [gap]
  refine max_le dist_nonneg (max_le ?_ ?_)
  · rw [Real.dist_eq]
    exact (show J.left-I.right ≤ -(x-y) by linarith [hx.2, hy.1]).trans (neg_le_abs _)
  · rw [Real.dist_eq]
    exact (show I.left-J.right ≤ x-y by linarith [hx.1, hy.2]).trans (le_abs_self _)

/-- The endpoint gap is the greatest lower bound of all actual pointwise
distances. Thus it has the ordinary set-distance meaning, including touching
and overlapping intervals. -/
theorem le_gap_iff {I J : Interval} {c : ℝ} :
    c ≤ I.gap J ↔ ∀ x ∈ I.carrier, ∀ y ∈ J.carrier, c ≤ dist x y := by
  constructor
  · exact fun hc _ hx _ hy => hc.trans (gap_le_dist hx hy)
  · intro h
    have hclosed : ∀ x ∈ Icc I.left I.right, ∀ y ∈ Icc J.left J.right,
        c ≤ dist x y := by
      intro x hx y hy
      have hxcl : x ∈ closure I.carrier := by
        rw [carrier, closure_Ioo I.proper.ne]
        exact hx
      have hycl : y ∈ closure J.carrier := by
        rw [carrier, closure_Ioo J.proper.ne]
        exact hy
      have hsub : I.carrier ⊆ {z : ℝ | c ≤ dist z y} := by
        intro z hz
        exact closure_minimal (fun w hw => h z hz w hw)
          (isClosed_le continuous_const (continuous_const.dist continuous_id)) hycl
      exact closure_minimal hsub
        (isClosed_le continuous_const (continuous_id.dist continuous_const)) hxcl
    by_cases hIJ : I.right ≤ J.left
    · calc
        c ≤ dist I.right J.left := hclosed _ ⟨I.proper.le,le_rfl⟩ _ ⟨le_rfl,J.proper.le⟩
        _ = J.left-I.right := by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hIJ)]; ring
        _ ≤ I.gap J := I.right_order_gap_le J
    by_cases hJI : J.right ≤ I.left
    · calc
        c ≤ dist I.left J.right := hclosed _ ⟨le_rfl,I.proper.le⟩ _ ⟨J.proper.le,le_rfl⟩
        _ = I.left-J.right := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hJI)]
        _ ≤ I.gap J := I.left_sub_right_le_gap J
    · have hxI : max I.left J.left ∈ Icc I.left I.right :=
        ⟨le_max_left _ _,max_le I.proper.le (lt_of_not_ge hIJ).le⟩
      have hxJ : max I.left J.left ∈ Icc J.left J.right :=
        ⟨le_max_right _ _,max_le (lt_of_not_ge hJI).le J.proper.le⟩
      exact (show c ≤ 0 by simpa using hclosed _ hxI _ hxJ).trans (I.gap_nonneg J)

theorem gap_eq_sInf (I J : Interval) :
    I.gap J = sInf {d : ℝ | ∃ x ∈ I.carrier, ∃ y ∈ J.carrier, d = dist x y} := by
  have hne : ({d : ℝ | ∃ x ∈ I.carrier, ∃ y ∈ J.carrier, d = dist x y}).Nonempty := by
    obtain ⟨x,hx⟩ := I.nonempty
    obtain ⟨y,hy⟩ := J.nonempty
    exact ⟨dist x y,x,hx,y,hy,rfl⟩
  have hglb : IsGLB {d : ℝ | ∃ x ∈ I.carrier, ∃ y ∈ J.carrier, d = dist x y} (I.gap J) := by
    constructor
    · rintro d ⟨x,hx,y,hy,rfl⟩
      exact gap_le_dist hx hy
    · intro c hc
      exact le_gap_iff.mpr (fun x hx y hy => hc ⟨x,hx,y,hy,rfl⟩)
  exact (hglb.csInf_eq hne).symm

/-- If both intervals meet an interval of radius r, their distance is at most 2r. -/
theorem gap_le_two_radius {I J : Interval} {x r : ℝ}
    (hI : (I.carrier ∩ Ioo (x-r) (x+r)).Nonempty)
    (hJ : (J.carrier ∩ Ioo (x-r) (x+r)).Nonempty) : I.gap J ≤ 2*r := by
  rcases hI with ⟨u, huI, hu⟩
  rcases hJ with ⟨v, hvJ, hv⟩
  apply (gap_le_dist huI hvJ).trans
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩

/-- The least open interval containing both input intervals. -/
@[expose] def hull (I J : Interval) : Interval where
  left := min I.left J.left
  right := max I.right J.right
  proper := (min_le_left _ _).trans_lt (I.proper.trans_le (le_max_left _ _))

theorem subset_hull_left (I J : Interval) : I.carrier ⊆ (I.hull J).carrier := by
  intro x hx
  exact ⟨(min_le_left _ _).trans_lt hx.1, hx.2.trans_le (le_max_left _ _)⟩

theorem subset_hull_right (I J : Interval) : J.carrier ⊆ (I.hull J).carrier := by
  intro x hx
  exact ⟨(min_le_right _ _).trans_lt hx.1, hx.2.trans_le (le_max_right _ _)⟩

theorem hull_comm (I J : Interval) : I.hull J = J.hull I := by
  ext <;> simp [hull, min_comm, max_comm]

/-- The convex hull costs at most the two interval lengths plus their distance.
This also applies when the inputs overlap or one contains the other. -/
theorem length_hull_le (I J : Interval) :
    (I.hull J).length ≤ I.length+J.length+I.gap J := by
  have h0 := I.gap_nonneg J
  have h1 := I.left_sub_right_le_gap J
  have h2 := I.right_order_gap_le J
  rcases le_total I.left J.left with hl | hl <;>
    rcases le_total I.right J.right with hr | hr
  · simp only [length, hull, min_eq_left hl, max_eq_right hr]
    linarith
  · simp only [length, hull, min_eq_left hl, max_eq_left hr]
    linarith [J.proper]
  · simp only [length, hull, min_eq_right hl, max_eq_right hr]
    linarith [I.proper]
  · simp only [length, hull, min_eq_right hl, max_eq_left hr]
    linarith

theorem disjoint_of_gap_pos {I J : Interval} (hgap : 0 < I.gap J) :
    Disjoint I.carrier J.carrier := by
  rw [disjoint_left]
  intro x hx hy
  have hnonpos : I.gap J ≤ 0 := by
    rw [gap]
    exact max_le le_rfl (max_le (by linarith [hx.2, hy.1])
      (by linarith [hx.1, hy.2]))
  exact (not_lt_of_ge hnonpos) hgap

theorem disjoint_of_separated {I J : Interval} {τ : ℝ} (hτ : 1 ≤ τ)
    (hsep : τ * min I.length J.length ≤ I.gap J) : Disjoint I.carrier J.carrier := by
  apply disjoint_of_gap_pos
  exact (mul_pos (by linarith : 0 < τ) (lt_min I.length_pos J.length_pos)).trans_le hsep

end Interval

end Cantor.Merging
