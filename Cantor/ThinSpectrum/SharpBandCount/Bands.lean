module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Genuine Floquet bands and endpoint geometry

A band is a nondegenerate closed interval whose endpoints are discriminant
edges and whose open interior is elliptic. Closed gaps therefore keep their
two incident bands distinct. Meeting a closed energy window includes bands
which merely touch a window endpoint.
-/

@[expose] public noncomputable section

namespace Cantor.ThinSpectrum.SharpBandCount

open Set Filter Topology

structure FloquetBand (f : ℝ→ℝ) where
  left : ℝ
  right : ℝ
  left_lt_right : left<right
  left_edge : |f left|=2
  right_edge : |f right|=2
  elliptic : ∀ x∈Ioo left right,|f x|<2

namespace FloquetBand

variable {f : ℝ→ℝ}

@[ext] theorem ext {b c : FloquetBand f} (hl : b.left=c.left) (hr : b.right=c.right) : b=c := by
  cases b
  cases c
  cases hl
  cases hr
  rfl

def carrier (b : FloquetBand f) : Set ℝ := Icc b.left b.right

def MeetsWindow (R : ℝ) (b : FloquetBand f) : Prop :=
  ∃ x∈b.carrier,x∈Icc (-R) R

def endpoint (b : FloquetBand f) (j : Fin 2) : ℝ := ![b.left,b.right] j

@[simp] theorem endpoint_zero (b : FloquetBand f) : b.endpoint 0=b.left := rfl
@[simp] theorem endpoint_one (b : FloquetBand f) : b.endpoint 1=b.right := rfl

theorem endpoint_edge (b : FloquetBand f) (j : Fin 2) : |f (b.endpoint j)|=2 := by
  fin_cases j
  · exact b.left_edge
  · exact b.right_edge

theorem eq_of_open_overlap {b c : FloquetBand f} {x : ℝ}
    (hb : x∈Ioo b.left b.right) (hc : x∈Ioo c.left c.right) : b=c := by
  have hl : b.left=c.left := by
    rcases lt_trichotomy b.left c.left with h | h | h
    · have hlt := b.elliptic c.left ⟨h,by linarith [hc.1,hb.2]⟩
      rw [c.left_edge] at hlt
      exact False.elim (lt_irrefl _ hlt)
    · exact h
    · have hlt := c.elliptic b.left ⟨h,by linarith [hb.1,hc.2]⟩
      rw [b.left_edge] at hlt
      exact False.elim (lt_irrefl _ hlt)
  have hr : b.right=c.right := by
    rcases lt_trichotomy b.right c.right with h | h | h
    · have hlt := c.elliptic b.right ⟨by linarith [hb.2,hc.1],h⟩
      rw [b.right_edge] at hlt
      exact False.elim (lt_irrefl _ hlt)
    · exact h
    · have hlt := b.elliptic c.right ⟨by linarith [hc.2,hb.1],h⟩
      rw [c.right_edge] at hlt
      exact False.elim (lt_irrefl _ hlt)
  exact ext hl hr

theorem left_injective : Function.Injective (left : FloquetBand f→ℝ) := by
  intro b c hl
  let x := (b.left+min b.right c.right)/2
  have hmin : b.left<min b.right c.right := lt_min b.left_lt_right (hl ▸ c.left_lt_right)
  apply eq_of_open_overlap (x:=x)
  · constructor <;> dsimp [x] <;> linarith [min_le_left b.right c.right]
  · constructor <;> dsimp [x] <;> linarith [min_le_right b.right c.right]

theorem right_injective : Function.Injective (right : FloquetBand f→ℝ) := by
  intro b c hr
  let x := (max b.left c.left+b.right)/2
  have hmax : max b.left c.left<b.right := max_lt b.left_lt_right (hr ▸ c.left_lt_right)
  apply eq_of_open_overlap (x:=x)
  · constructor <;> dsimp [x] <;> linarith [le_max_left b.left c.left]
  · constructor <;> dsimp [x] <;> linarith [le_max_right b.left c.left]

theorem endpoint_injective (j : Fin 2) : Function.Injective (fun b : FloquetBand f=>b.endpoint j) := by
  fin_cases j
  · exact left_injective
  · exact right_injective

theorem stationary_of_adjacent (b c : FloquetBand f) (h : b.right=c.left) : deriv f b.right=0 := by
  let e := b.right
  have hnb : Ioo b.left c.right∈𝓝 e :=
    Ioo_mem_nhds b.left_lt_right (by dsimp [e];rw [h];exact c.left_lt_right)
  have hnear : ∀ᶠ x in 𝓝 e,|f x|≤2 := by
    filter_upwards [hnb] with x hx
    rcases lt_trichotomy x e with hlt | heq | hgt
    · exact (b.elliptic x ⟨hx.1,hlt⟩).le
    · rw [heq]
      exact b.right_edge.le
    · exact (c.elliptic x ⟨by dsimp [e] at hgt;rw [←h];exact hgt,hx.2⟩).le
  by_cases hpos : 0≤f e
  · have heq : f e=2 := by simpa only [e,abs_of_nonneg hpos] using b.right_edge
    have hmax : IsLocalMax f e := by
      filter_upwards [hnear] with x hx
      exact (le_abs_self (f x)).trans (heq ▸ hx)
    exact hmax.deriv_eq_zero
  · have hneg : f e<0 := lt_of_not_ge hpos
    have heq : f e= -2 := by have hb := b.right_edge;rw [abs_of_neg hneg] at hb;linarith
    have hmin : IsLocalMin f e := by
      filter_upwards [hnear] with x hx
      have h := neg_abs_le (f x)
      linarith
    exact hmin.deriv_eq_zero

theorem window_left_le {R : ℝ} {b : FloquetBand f} (h : MeetsWindow R b) : b.left≤R := by
  obtain ⟨x,hx,hR⟩ := h
  exact hx.1.trans hR.2

theorem window_right_ge {R : ℝ} {b : FloquetBand f} (h : MeetsWindow R b) : -R≤b.right := by
  obtain ⟨x,hx,hR⟩ := h
  exact hR.1.trans hx.2

end FloquetBand

#print axioms FloquetBand.eq_of_open_overlap
#print axioms FloquetBand.stationary_of_adjacent

end Cantor.ThinSpectrum.SharpBandCount
