module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

/-! # Finite interval covers from the actual finite set of band edges

A continuous real discriminant can cross the boundary levels ±2 only at
its actual band edges. Consecutive edges therefore delimit elliptic
intervals. A proved bound for all such intervals gives an explicit cover
by one interval of that length starting at each edge or window endpoint.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum.BandCount

open Set

theorem continuous_lt_on_interval_of_no_boundary {f : ℝ → ℝ} (hf : Continuous f)
    {a b x level : ℝ} (hx : x∈Ioo a b) (hfx : f x < level)
    (hno : ∀ y∈Ioo a b, f y≠level) : ∀ y∈Ioo a b, f y < level := by
  intro y hy
  by_contra hfy
  have hlevel : level∈uIcc (f x) (f y) := mem_uIcc.mpr (Or.inl ⟨hfx.le,le_of_not_gt hfy⟩)
  obtain ⟨z,hz,hfz⟩ := intermediate_value_uIcc hf.continuousOn hlevel
  have hzab : z∈Ioo a b := by
    rcases mem_uIcc.mp hz with hz | hz
    · constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]
    · constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]
  exact hno z hzab hfz

theorem interval_cover_of_finite_edges {f : ℝ → ℝ} (hf : Continuous f)
    {A B delta : ℝ} (hdelta : 0 ≤ delta) (S : Finset ℝ) (hA : A∈S) (hB : B∈S)
    (hedge : ∀ x∈Icc A B, |f x|=2 → x∈S)
    (hnarrow : ∀ a b : ℝ, a<b → Ioo a b⊆Icc A B →
      (∀ y∈Ioo a b, |f y|<2) → b-a ≤ delta) :
    ∀ x∈Icc A B, |f x|≤2 → ∃ a∈S, x∈Icc a (a+delta) := by
  classical
  intro x hx hfx
  by_cases hxS : x∈S
  · exact ⟨x,hxS,le_rfl,by linarith⟩
  let L := S.filter (fun y => y≤x)
  let U := S.filter (fun y => x≤y)
  have hL : L.Nonempty := ⟨A,Finset.mem_filter.mpr ⟨hA,hx.1⟩⟩
  have hU : U.Nonempty := ⟨B,Finset.mem_filter.mpr ⟨hB,hx.2⟩⟩
  let a := L.max' hL
  let b := U.min' hU
  have ha := Finset.mem_filter.mp (Finset.max'_mem L hL)
  have hb := Finset.mem_filter.mp (Finset.min'_mem U hU)
  have hax : a<x := lt_of_le_of_ne ha.2 (fun heq => hxS (heq ▸ ha.1))
  have hxb : x<b := lt_of_le_of_ne hb.2 (fun heq => hxS (heq.symm ▸ hb.1))
  have hAa : A≤a := Finset.le_max' L A (Finset.mem_filter.mpr ⟨hA,hx.1⟩)
  have hbB : b≤B := Finset.min'_le U B (Finset.mem_filter.mpr ⟨hB,hx.2⟩)
  have hnotS : ∀ y∈Ioo a b, y∉S := by
    intro y hy hyS
    by_cases hyx : y≤x
    · have hya : y≤a := Finset.le_max' L y (Finset.mem_filter.mpr ⟨hyS,hyx⟩)
      linarith [hy.1]
    · have hby : b≤y := Finset.min'_le U y (Finset.mem_filter.mpr ⟨hyS,le_of_not_ge hyx⟩)
      linarith [hy.2]
  have hwindow : Ioo a b⊆Icc A B := fun y hy => ⟨hAa.trans hy.1.le,hy.2.le.trans hbB⟩
  have hxstrict : |f x|<2 := lt_of_le_of_ne hfx (fun heq => hxS (hedge x hx heq))
  have hstrict : ∀ y∈Ioo a b, |f y|<2 :=
    continuous_lt_on_interval_of_no_boundary hf.abs ⟨hax,hxb⟩ hxstrict
      (fun y hy heq => hnotS y hy (hedge y (hwindow hy) heq))
  have hlength := hnarrow a b (hax.trans hxb) hwindow hstrict
  exact ⟨a,ha.1,hax.le,by linarith⟩

#print axioms continuous_lt_on_interval_of_no_boundary
#print axioms interval_cover_of_finite_edges

end Cantor.ThinSpectrum.BandCount
