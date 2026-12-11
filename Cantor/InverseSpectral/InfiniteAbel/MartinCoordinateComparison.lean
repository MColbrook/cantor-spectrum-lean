module

public import Cantor.InverseSpectral.InfiniteAbel.RegionComparison

/-! # Harmonic-coordinate comparison with the actual Martin separator

These are ordinary harmonic-function inequalities. A positive lower
bound for the Martin function on a vertical line separates the chosen
gap. On its two sides, logarithmic-barrier uniqueness bounds the
coordinate and its complement by a multiple of that Martin function.
No maximum principle at infinity or DCT is postulated.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex MeasureTheory Set TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem bounded_subharmonic_le_martin_on_region {E A : Set ℝ}
    (hE : IsClosed E) (hA : MeasurableSet A) (hb : IsBounded A)
    (hm : 0 < volume.real A) (hsub : A ⊆ E) {omega M : ℂ → ℝ} {S : Set ℂ}
    (hS : IsOpen S) (hoc : Continuous omega) (hMc : Continuous M)
    (hoh : SubharmonicOn omega ((realCarrier E)ᶜ ∩ S))
    (hMh : HarmonicOnNhd M (realCarrier E)ᶜ)
    (hob : ∀ z, omega z ≤ 1) (hM0 : ∀ z, 0 ≤ M z)
    {C : ℝ} (hC : 0 ≤ C)
    (hfrontier : ∀ z ∈ frontier S, omega z ≤ C * M z)
    (htrace : ∀ z ∈ realCarrier E, z ∈ S → omega z ≤ C * M z) :
    ∀ z ∈ S, omega z ≤ C * M z := by
  let u : ℂ → ℝ := fun z => omega z - C * M z
  have huc : Continuous u := by convert! hoc.sub (continuous_const.mul hMc) using 1
  have huh : SubharmonicOn u ((realCarrier E)ᶜ ∩ S) := by
    convert! hoh.sub_harmonicOnNhd ((hMh.const_smul (c := C)).mono inter_subset_left)
      ((isClosed_realCarrier hE).isOpen_compl.inter hS) using 1
  have hle := bounded_subharmonic_nonpos_on_region hE hA hb hm hsub hS huc
    huh
    (fun z hz => sub_nonpos.mpr (hfrontier z hz))
    (fun z hz hzS => sub_nonpos.mpr (htrace z hz hzS)) zero_le_one
    (fun z _ _ => by
      dsimp only [u]
      exact (sub_le_self _ (mul_nonneg hC (hM0 z))).trans (hob z))
  exact fun z hz => sub_nonpos.mp (hle z hz)

theorem subharmonic_coordinate_martin_separator {E A : Set ℝ}
    (hE : IsClosed E) (hA : MeasurableSet A) (hb : IsBounded A)
    (hm : 0 < volume.real A) (hsub : A ⊆ E) {omega M : ℂ → ℝ}
    (hoc : Continuous omega) (hMc : Continuous M)
    (hMh : HarmonicOnNhd M (realCarrier E)ᶜ)
    (hob : ∀ z, omega z ∈ Icc (0 : ℝ) 1) (hM0 : ∀ z, 0 ≤ M z)
    {a b c C : ℝ} (hac : a < c) (hcb : c < b) (hC : 0 ≤ C)
    (holeft : SubharmonicOn omega {z : ℂ | z.re < b})
    (horight : SubharmonicOn (fun z => 1 - omega z) {z : ℂ | a < z.re})
    (hgap : Disjoint E (Ioo a b))
    (htrace : ∀ z ∈ realCarrier E, omega z = if b ≤ z.re then 1 else 0)
    (hline : ∀ z : ℂ, z.re = c → 1 ≤ C * M z) :
    (∀ z : ℂ, z.re < c → omega z ≤ C * M z) ∧
      (∀ z : ℂ, c < z.re → 1 - omega z ≤ C * M z) := by
  have hleft := bounded_subharmonic_le_martin_on_region hE hA hb hm hsub
    (isOpen_lt Complex.continuous_re continuous_const) hoc hMc
    (holeft.mono (by intro z hz; have h : z.re < c := hz.2; change z.re < b; linarith)) hMh
    (fun z => (hob z).2) hM0 hC
    (fun z hz => (hob z).2.trans (hline z
      (frontier_lt_subset_eq Complex.continuous_re continuous_const hz)))
    (fun z hz hzS => by
      have hzb : ¬b ≤ z.re := by change z.re < c at hzS; linarith
      rw [htrace z hz, ite_eq_right hzb]
      exact mul_nonneg hC (hM0 z))
  have hright := bounded_subharmonic_le_martin_on_region hE hA hb hm hsub
    (isOpen_lt continuous_const Complex.continuous_re) (continuous_const.sub hoc) hMc
    (horight.mono (by intro z hz; have h : c < z.re := hz.2; change a < z.re; linarith)) hMh
    (fun z => by change 1 - omega z ≤ 1; linarith [(hob z).1]) hM0 hC
    (fun z hz => (show 1 - omega z ≤ 1 by linarith [(hob z).1]).trans
      (hline z (frontier_lt_subset_eq continuous_const Complex.continuous_re hz).symm))
    (fun z hz hzS => by
      change 1 - omega z ≤ C * M z
      have hzb : b ≤ z.re := by
        by_contra hbad
        have hza : a < z.re := by change c < z.re at hzS; linarith
        exact Set.disjoint_left.mp hgap hz.2 ⟨hza, lt_of_not_ge hbad⟩
      rw [htrace z hz, ite_eq_left hzb, sub_self]
      exact mul_nonneg hC (hM0 z))
  exact ⟨fun z hz => hleft z hz, fun z hz => hright z hz⟩

#print axioms bounded_subharmonic_le_martin_on_region
#print axioms subharmonic_coordinate_martin_separator

end Cantor.InverseSpectral.InfiniteAbel
