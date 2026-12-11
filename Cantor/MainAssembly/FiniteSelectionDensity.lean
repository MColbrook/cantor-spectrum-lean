module

public import Cantor.MainAssembly.GapSelections
public import Cantor.MainAssembly.FilledGapHomogeneity
public import Cantor.Operators.FiniteBandSigns

/-! # Uniform density of actual finite selections of the original gaps

Every arbitrary finite selection is represented by its actual ordered
finite gap data. Its bands are exactly the original half-line set with
all other gaps filled. The proved homogeneity constant is independent of
the selection, and its total gap budget is bounded by the original tsum.
These are original finite selections; no claim about moving-endpoint
fixed-frequency approximants is made.
-/

@[expose] public noncomputable section

namespace Cantor.MainAssembly

open Set MeasureTheory Cantor.InverseSpectral.Realization
open scoped BigOperators

variable {E : Set ℝ} {S : Finset (ComplementaryGap E)}
  (D : FiniteGapData S.card) (e : Fin S.card≃S)
  (hleft : ∀ i, D.left i=(e i).val.left)
  (hright : ∀ i, D.right i=(e i).val.right)

include e hleft hright in
theorem finiteBands_eq_filledGapSet :
    D.finiteBands=filledGapSet E (S : Set (ComplementaryGap E)) := by
  have hunion : (⋃i : Fin S.card, Ioo (D.left i) (D.right i))=
      ⋃g∈(S : Set (ComplementaryGap E)),g.carrier := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      apply mem_iUnion.mpr
      refine ⟨(e i).val,mem_iUnion.mpr ⟨(e i).property,?_⟩⟩
      simpa only [hleft i,hright i] using hi
    · intro hx
      obtain ⟨g,hg⟩ := mem_iUnion.mp hx
      obtain ⟨hgS,hgx⟩ := mem_iUnion.mp hg
      obtain ⟨i,hi⟩ := e.surjective ⟨g,hgS⟩
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      rw [hleft i,hright i,hi]
      exact hgx
  change Ici 0\(⋃i : Fin S.card, Ioo (D.left i) (D.right i))=
    Ici 0\(⋃g∈(S : Set (ComplementaryGap E)),g.carrier)
  rw [hunion]

include e hleft hright in
theorem finiteGapData_density (hclosed : IsClosed E) (hmin : IsLeast E 0)
    (hunbounded : ¬BddAbove E) {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀ x∈E, ∀ r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r))) :
    ∀ x∈D.finiteBands, ∀ r : ℝ, 0<r →
      ENNReal.ofReal (((min kappa 1)/2)*r)≤
        volume (D.finiteBands∩Ioo (x-r) (x+r)) := by
  rw [finiteBands_eq_filledGapSet D e hleft hright]
  exact filledGapSet_density hclosed hmin hunbounded hkappa hden _

include e hleft hright in
theorem sum_finiteGapData_width_eq :
    (∑i : Fin S.card, (D.right i-D.left i))=∑g∈S,g.width := by
  calc
    _ = ∑i : Fin S.card, (e i).val.width := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hleft i,hright i]
    _ = ∑g : S, g.val.width := e.sum_comp (fun g : S=>g.val.width)
    _ = _ := Finset.sum_coe_sort S (fun g : ComplementaryGap E=>g.width)

include e hleft hright in
theorem sum_finiteGapData_width_le_tsum
    (hs : Summable (ComplementaryGap.width (E:=E))) :
    (∑i : Fin S.card, (D.right i-D.left i))≤∑'g : ComplementaryGap E,g.width := by
  rw [sum_finiteGapData_width_eq D e hleft hright]
  exact hs.sum_le_tsum S (fun g _=>g.width_pos.le)

/-- An arbitrary finite subfamily has actual finite gap data with a uniform
positive density constant and the original total-gap norm budget. -/
theorem exists_finiteGapData_with_density (hclosed : IsClosed E) (hmin : IsLeast E 0)
    (hunbounded : ¬BddAbove E) {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀ x∈E, ∀ r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (hs : Summable (ComplementaryGap.width (E:=E))) (S : Finset (ComplementaryGap E)) :
    ∃ D : FiniteGapData S.card, ∃ e : Fin S.card≃S,
      (∀i,D.left i=(e i).val.left) ∧ (∀i,D.right i=(e i).val.right) ∧
      D.finiteBands=filledGapSet E (S : Set (ComplementaryGap E)) ∧
      (∀ x∈D.finiteBands, ∀ r : ℝ, 0<r →
        ENNReal.ofReal (((min kappa 1)/2)*r)≤volume (D.finiteBands∩Ioo (x-r) (x+r))) ∧
      (∑i : Fin S.card, (D.right i-D.left i))≤∑'g : ComplementaryGap E,g.width := by
  obtain ⟨D,e,hleft,hright⟩ := ComplementaryGap.exists_finiteGapData hmin hkappa hden S
  exact ⟨D,e,hleft,hright,finiteBands_eq_filledGapSet D e hleft hright,
    finiteGapData_density D e hleft hright hclosed hmin hunbounded hkappa hden,
    sum_finiteGapData_width_le_tsum D e hleft hright hs⟩

#print axioms finiteBands_eq_filledGapSet
#print axioms finiteGapData_density
#print axioms sum_finiteGapData_width_eq
#print axioms sum_finiteGapData_width_le_tsum
#print axioms exists_finiteGapData_with_density

end Cantor.MainAssembly

