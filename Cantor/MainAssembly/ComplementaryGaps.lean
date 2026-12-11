module

public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Bases
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic.Linarith

/-! # The actual countable complementary gaps of a closed half-line set

Gaps are endpoint pairs in the closed set whose open interiors avoid it.
They are proved disjoint, countable, and exhaustive. The index type allows
empty, finite and infinite gap families and imposes no enumeration order.
-/

@[expose] public section

noncomputable section

namespace Cantor.MainAssembly

open Set MeasureTheory
open scoped BigOperators ENNReal

def ComplementaryGap (E : Set ℝ) : Type :=
  {p : ℝ × ℝ // p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 < p.2 ∧
    ∀ x ∈ Ioo p.1 p.2, x ∉ E}

namespace ComplementaryGap

variable {E : Set ℝ}

abbrev left (g : ComplementaryGap E) : ℝ := g.val.1
abbrev right (g : ComplementaryGap E) : ℝ := g.val.2
abbrev carrier (g : ComplementaryGap E) : Set ℝ := Ioo g.left g.right
abbrev width (g : ComplementaryGap E) : ℝ := g.right-g.left

theorem left_mem (g : ComplementaryGap E) : g.left ∈ E := g.property.1
theorem right_mem (g : ComplementaryGap E) : g.right ∈ E := g.property.2.1
theorem left_lt_right (g : ComplementaryGap E) : g.left < g.right := g.property.2.2.1
theorem width_pos (g : ComplementaryGap E) : 0 < g.width := sub_pos.mpr g.left_lt_right
theorem not_mem (g : ComplementaryGap E) {x : ℝ} (hx : x ∈ g.carrier) : x ∉ E :=
  g.property.2.2.2 x hx

theorem eq_of_mem_inter {g h : ComplementaryGap E} {x : ℝ}
    (hg : x ∈ g.carrier) (hh : x ∈ h.carrier) : g=h := by
  have hl : g.left=h.left := by
    rcases lt_trichotomy g.left h.left with hlt | heq | hgt
    · exact False.elim (g.not_mem ⟨hlt,by linarith [hh.1,hg.2]⟩ h.left_mem)
    · exact heq
    · exact False.elim (h.not_mem ⟨hgt,by linarith [hg.1,hh.2]⟩ g.left_mem)
  have hr : g.right=h.right := by
    rcases lt_trichotomy g.right h.right with hlt | heq | hgt
    · exact False.elim (h.not_mem ⟨by linarith [hg.2,hh.1],hlt⟩ g.right_mem)
    · exact heq
    · exact False.elim (g.not_mem ⟨by linarith [hh.2,hg.1],hgt⟩ h.right_mem)
  exact Subtype.ext (Prod.ext hl hr)

theorem pairwise_disjoint : Pairwise (fun g h : ComplementaryGap E =>
    Disjoint g.carrier h.carrier) := by
  intro g h hne
  rw [disjoint_left]
  intro x hg hh
  exact hne (eq_of_mem_inter hg hh)

instance countable : Countable (ComplementaryGap E) :=
  pairwise_disjoint.countable_of_isOpen_disjoint (fun _ => isOpen_Ioo)
    (fun g => nonempty_Ioo.mpr g.left_lt_right)

theorem exists_gap_of_not_mem (hE : IsClosed E) (h0 : (0:ℝ)∈E)
    (hU : ¬BddAbove E) {x : ℝ} (hx : 0≤x) (hxE : x∉E) :
    ∃ g : ComplementaryGap E, x∈g.carrier := by
  let L := E ∩ Iic x
  let R := E ∩ Ici x
  have hLne : L.Nonempty := ⟨0,h0,hx⟩
  have hLb : BddAbove L := ⟨x,fun _ hy => hy.2⟩
  obtain ⟨y,hyE,hxy⟩ := not_bddAbove_iff.mp hU x
  have hRne : R.Nonempty := ⟨y,hyE,hxy.le⟩
  have hRb : BddBelow R := ⟨x,fun _ hy => hy.2⟩
  have ha : sSup L ∈ L := (hE.inter isClosed_Iic).csSup_mem hLne hLb
  have hb : sInf R ∈ R := (hE.inter isClosed_Ici).csInf_mem hRne hRb
  have hax : sSup L < x := lt_of_le_of_ne ha.2 (fun heq => hxE (heq ▸ ha.1))
  have hxb : x < sInf R := lt_of_le_of_ne hb.2 (fun heq => hxE (heq.symm ▸ hb.1))
  refine ⟨⟨(sSup L,sInf R),ha.1,hb.1,hax.trans hxb,?_⟩,hax,hxb⟩
  intro z hz hzE
  by_cases hzx : z≤x
  · exact (not_lt_of_ge (le_csSup hLb (show z∈L from ⟨hzE,hzx⟩))) hz.1
  · exact (not_lt_of_ge (csInf_le hRb (show z∈R from ⟨hzE,le_of_not_ge hzx⟩))) hz.2

theorem iUnion_carrier (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) :
    (⋃ g : ComplementaryGap E, g.carrier) = Ici 0 \ E := by
  ext x
  constructor
  · intro hx
    obtain ⟨g,hg⟩ := mem_iUnion.mp hx
    exact ⟨(hmin.2 g.left_mem).trans hg.1.le,g.not_mem hg⟩
  · intro hx
    obtain ⟨g,hg⟩ := exists_gap_of_not_mem hE hmin.1 hU hx.1 hx.2
    exact mem_iUnion.mpr ⟨g,hg⟩

theorem ofReal_tsum_width (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) (hs : Summable (width (E:=E))) :
    ENNReal.ofReal (∑' g : ComplementaryGap E, g.width) = volume (Ici 0 \ E) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun g => g.width_pos.le) hs]
  simp_rw [← Real.volume_Ioo]
  rw [← measure_iUnion pairwise_disjoint (fun _ => measurableSet_Ioo),
    iUnion_carrier hE hmin hU]

theorem summable_width (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) (hfinite : volume (Ici 0 \ E) ≠ ∞) :
    Summable (width (E:=E)) := by
  have hsum : (∑' g : ComplementaryGap E, ENNReal.ofReal g.width) =
      volume (Ici 0 \ E) := by
    simp_rw [← Real.volume_Ioo]
    rw [← measure_iUnion pairwise_disjoint (fun _ => measurableSet_Ioo),
      iUnion_carrier hE hmin hU]
  have hs := ENNReal.summable_toReal (hsum ▸ hfinite)
  convert hs using 1
  funext g
  exact (ENNReal.toReal_ofReal g.width_pos.le).symm

theorem tsum_width_eq_measure (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) (hfinite : volume (Ici 0 \ E) ≠ ∞) :
    (∑' g : ComplementaryGap E, g.width) = (volume (Ici 0 \ E)).toReal := by
  have h := congrArg ENNReal.toReal
    (ofReal_tsum_width hE hmin hU (summable_width hE hmin hU hfinite))
  rwa [ENNReal.toReal_ofReal (tsum_nonneg (fun g => g.width_pos.le))] at h

theorem left_pos_of_density (hmin : IsLeast E 0) {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀ x∈E, ∀ r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
    (g : ComplementaryGap E) : 0<g.left := by
  have hnonneg : 0≤g.left := hmin.2 g.left_mem
  by_contra hpos
  have hl : g.left=0 := le_antisymm (le_of_not_gt hpos) hnonneg
  let r := g.right/2
  have hr : 0<r := by dsimp [r]; linarith [g.left_lt_right]
  have hsub : E ∩ Ioo (0-r) (0+r) ⊆ {(0:ℝ)} := by
    intro y hy
    by_cases hy0 : y=0
    · exact hy0
    · have hyl : g.left<y := by rw [hl]; exact lt_of_le_of_ne (hmin.2 hy.1) (Ne.symm hy0)
      have hyr : y<g.right := by dsimp [r] at hy; linarith [hy.2.2]
      exact False.elim (g.not_mem ⟨hyl,hyr⟩ hy.1)
  have hz : volume (E ∩ Ioo (0-r) (0+r))=0 :=
    le_antisymm (by simpa using measure_mono (μ:=volume) hsub) zero_le
  have hd := hden 0 hmin.1 r hr
  rw [hz] at hd
  exact (not_lt_of_ge hd) (ENNReal.ofReal_pos.mpr (mul_pos hkappa hr))

end ComplementaryGap

#print axioms ComplementaryGap.eq_of_mem_inter
#print axioms ComplementaryGap.pairwise_disjoint
#print axioms ComplementaryGap.countable
#print axioms ComplementaryGap.exists_gap_of_not_mem
#print axioms ComplementaryGap.iUnion_carrier
#print axioms ComplementaryGap.ofReal_tsum_width
#print axioms ComplementaryGap.summable_width
#print axioms ComplementaryGap.tsum_width_eq_measure
#print axioms ComplementaryGap.left_pos_of_density

end Cantor.MainAssembly
