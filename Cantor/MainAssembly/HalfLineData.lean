module

public import Cantor.MainAssembly.ComplementaryGaps
public import Cantor.Geometry

/-! # The prescribed half-line spectrum and its exact gap budget

For the actual geometric output B, adjoining [1,∞) supplies every topological,
measure and gap hypothesis of the inverse spectral proposition. No inverse
realization is assumed by these geometric lemmas.
-/

@[expose] public section

noncomputable section

namespace Cantor.MainAssembly

open Set MeasureTheory
open scoped BigOperators ENNReal

abbrev halfLineSet (B : Set ℝ) : Set ℝ := B ∪ Ici 1

theorem halfLineSet_isClosed {B : Set ℝ} (hB : IsCompact B) :
    IsClosed (halfLineSet B) := hB.isClosed.union isClosed_Ici

theorem halfLineSet_isLeast {B : Set ℝ} (hB : B⊆Icc 0 1) (h0 : (0:ℝ)∈B) :
    IsLeast (halfLineSet B) 0 := by
  refine ⟨Or.inl h0,?_⟩
  intro x hx
  rcases hx with hx | hx
  · exact (hB hx).1
  · exact (by norm_num : (0:ℝ)≤1).trans hx

theorem halfLineSet_unbounded (B : Set ℝ) : ¬BddAbove (halfLineSet B) := by
  rw [not_bddAbove_iff]
  intro r
  exact ⟨max (r+1) 1,Or.inr (le_max_right _ _),
    (by linarith : r<r+1).trans_le (le_max_left _ _)⟩

theorem halfLineSet_complement {B : Set ℝ} (h1 : (1:ℝ)∈B) :
    Ici 0 \ halfLineSet B = Icc 0 1 \ B := by
  ext x
  constructor
  · intro hx
    refine ⟨⟨hx.1,?_⟩,fun h => hx.2 (Or.inl h)⟩
    have hn : ¬1≤x := fun h => hx.2 (Or.inr h)
    exact (lt_of_not_ge hn).le
  · intro hx
    refine ⟨hx.1.1,?_⟩
    rintro (hb | ht)
    · exact hx.2 hb
    · have heq : x=1 := le_antisymm hx.1.2 ht
      exact hx.2 (heq ▸ h1)

theorem unit_complement_measure_finite (B : Set ℝ) : volume (Icc 0 1 \ B) ≠ ∞ :=
  ne_top_of_le_ne_top (by simp) (measure_mono sdiff_subset)

theorem unit_complement_measure_lt {B : Set ℝ} {gamma : ℝ}
    (hB : IsCompact B) (hsub : B⊆Icc 0 1) (hg : gamma<1)
    (hm : ENNReal.ofReal (1-gamma)<volume B) :
    (volume (Icc 0 1 \ B)).toReal < gamma := by
  have hBfin : volume B ≠ ∞ := ne_top_of_le_ne_top (by simp) (measure_mono hsub)
  have hBreal := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hBfin).mpr hm
  rw [ENNReal.toReal_ofReal (by linarith : 0≤1-gamma)] at hBreal
  have hsum := congrArg ENNReal.toReal
    (measure_sdiff_add_inter (μ:=volume) (Icc (0:ℝ) 1) hB.measurableSet)
  rw [inter_eq_right.mpr hsub,ENNReal.toReal_add (unit_complement_measure_finite B) hBfin] at hsum
  norm_num at hsum
  linarith

theorem halfLineSet_gap_sum {B : Set ℝ} {gamma : ℝ}
    (hB : IsCompact B) (hsub : B⊆Icc 0 1) (h0 : (0:ℝ)∈B) (h1 : (1:ℝ)∈B)
    (hg : gamma<1) (hm : ENNReal.ofReal (1-gamma)<volume B) :
    Summable (ComplementaryGap.width (E:=halfLineSet B)) ∧
      (∑' g : ComplementaryGap (halfLineSet B),g.width)<gamma := by
  have hclosed := halfLineSet_isClosed hB
  have hmin := halfLineSet_isLeast hsub h0
  have hU := halfLineSet_unbounded B
  have hcomp := halfLineSet_complement h1
  have hfinite : volume (Ici 0 \ halfLineSet B) ≠ ∞ := by
    rw [hcomp]
    exact unit_complement_measure_finite B
  refine ⟨ComplementaryGap.summable_width hclosed hmin hU hfinite,?_⟩
  rw [ComplementaryGap.tsum_width_eq_measure hclosed hmin hU hfinite,hcomp]
  exact unit_complement_measure_lt hB hsub hg hm

theorem halfLineSet_density {B : Set ℝ} (hsub : B⊆Icc 0 1) (h0 : (0:ℝ)∈B)
    (hden : ∀ x∈B, ∀ r : ℝ, 0<r → r≤1 →
      ENNReal.ofReal ((7/16:ℝ)*r) ≤ volume (B ∩ Ioo (x-r) (x+r))) :
    ∀ x∈halfLineSet B, ∀ r : ℝ, 0<r →
      ENNReal.ofReal ((7/16:ℝ)*r) ≤ volume (halfLineSet B ∩ Ioo (x-r) (x+r)) :=
  Cantor.halfLine_extension_density hsub h0 (by norm_num) (by norm_num) hden

theorem halfLineSet_gap_left_pos {B : Set ℝ} (hsub : B⊆Icc 0 1) (h0 : (0:ℝ)∈B)
    (hden : ∀ x∈B, ∀ r : ℝ, 0<r → r≤1 →
      ENNReal.ofReal ((7/16:ℝ)*r) ≤ volume (B ∩ Ioo (x-r) (x+r)))
    (g : ComplementaryGap (halfLineSet B)) : 0<g.left :=
  ComplementaryGap.left_pos_of_density (halfLineSet_isLeast hsub h0)
    (by norm_num) (halfLineSet_density hsub h0 hden) g

#print axioms halfLineSet_isClosed
#print axioms halfLineSet_isLeast
#print axioms halfLineSet_unbounded
#print axioms halfLineSet_complement
#print axioms unit_complement_measure_lt
#print axioms halfLineSet_gap_sum
#print axioms halfLineSet_density
#print axioms halfLineSet_gap_left_pos

end Cantor.MainAssembly
