module

public import Cantor.MainAssembly.ComplementaryGaps
public import Cantor.InverseSpectral.Realization.FiniteGapData
public import Mathlib.Data.Finset.Sort

/-! # Actual finite ordered selections of a homogeneous set's gaps

Positive local density excludes touching gap endpoints. Every arbitrary
finite subfamily can then be sorted into the genuine finite-gap data already
used by the constructed Abel inverse. No global increasing enumeration of
the infinite gap family is assumed.
-/

@[expose] public noncomputable section

namespace Cantor.MainAssembly.ComplementaryGap

open Set MeasureTheory Cantor.InverseSpectral.Realization

variable {E : Set ℝ}

theorem left_injective : Function.Injective (left (E:=E)) := by
  intro g h heq
  let r := min g.right h.right
  let x := (g.left+r)/2
  have hr : g.left<r := lt_min g.left_lt_right (heq.symm ▸ h.left_lt_right)
  have hg : x∈g.carrier := ⟨by dsimp [x]; linarith,
    by dsimp [x]; have := min_le_left g.right h.right; dsimp [r] at hr; linarith⟩
  have hh : x∈h.carrier := ⟨by dsimp [x]; linarith,
    by dsimp [x]; have := min_le_right g.right h.right; dsimp [r] at hr; linarith⟩
  exact eq_of_mem_inter hg hh

theorem right_ne_left_of_density {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀ x∈E, ∀ r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (g h : ComplementaryGap E) : g.right≠h.left := by
  intro heq
  let x := g.right
  let r := min g.width h.width/2
  have hr : 0<r := div_pos (lt_min g.width_pos h.width_pos) (by norm_num)
  have hrg : r<g.width := by
    have hle := min_le_left g.width h.width
    dsimp [r]
    linarith [g.width_pos]
  have hrh : r<h.width := by
    have hle := min_le_right g.width h.width
    dsimp [r]
    linarith [h.width_pos]
  have hsub : E∩Ioo (x-r) (x+r)⊆{x} := by
    intro y hy
    rcases lt_trichotomy y x with hlt | heqy | hgt
    · have hyl : g.left<y := by dsimp [width,x] at hrg hlt hy; linarith [hy.2.1]
      exact False.elim (g.not_mem ⟨hyl,hlt⟩ hy.1)
    · exact heqy
    · have hyr : y<h.right := by dsimp [width,x] at hrh hgt hy; rw [← heq] at hrh; linarith [hy.2.2]
      exact False.elim (h.not_mem ⟨by simpa only [x,heq] using hgt,hyr⟩ hy.1)
  have hz : volume (E∩Ioo (x-r) (x+r))=0 :=
    le_antisymm (by simpa using measure_mono (μ:=volume) hsub) zero_le
  have hd := hden x g.right_mem r hr
  rw [hz] at hd
  exact (not_lt_of_ge hd) (ENNReal.ofReal_pos.mpr (mul_pos hkappa hr))

theorem right_lt_left_of_density {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀ x∈E, ∀ r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    {g h : ComplementaryGap E} (hleft : g.left<h.left) : g.right<h.left := by
  have hle : g.right≤h.left := by
    by_contra hbad
    exact g.not_mem ⟨hleft,lt_of_not_ge hbad⟩ h.left_mem
  exact lt_of_le_of_ne hle (right_ne_left_of_density hkappa hden g h)

theorem exists_sorted_equiv (S : Finset (ComplementaryGap E)) :
    ∃ e : Fin S.card ≃ S, StrictMono (fun i => (e i).val.left) := by
  letI : LinearOrder (ComplementaryGap E) := LinearOrder.lift' left left_injective
  let e := S.orderIsoOfFin rfl
  refine ⟨e.toEquiv,?_⟩
  intro i j hij
  exact e.strictMono hij

theorem exists_finiteGapData (hmin : IsLeast E 0) {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀ x∈E, ∀ r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (S : Finset (ComplementaryGap E)) :
    ∃ D : FiniteGapData S.card, ∃ e : Fin S.card ≃ S,
      (∀ i, D.left i=(e i).val.left) ∧ (∀ i, D.right i=(e i).val.right) := by
  obtain ⟨e,he⟩ := exists_sorted_equiv S
  let D : FiniteGapData S.card :=
    { left := fun i => (e i).val.left
      right := fun i => (e i).val.right
      left_pos := fun i => left_pos_of_density hmin hkappa hden (e i).val
      width_pos := fun i => (e i).val.left_lt_right
      separated := fun i j hij => right_lt_left_of_density hkappa hden (he hij) }
  exact ⟨D,e,fun _ => rfl,fun _ => rfl⟩

#print axioms left_injective
#print axioms right_ne_left_of_density
#print axioms right_lt_left_of_density
#print axioms exists_sorted_equiv
#print axioms exists_finiteGapData

end Cantor.MainAssembly.ComplementaryGap
