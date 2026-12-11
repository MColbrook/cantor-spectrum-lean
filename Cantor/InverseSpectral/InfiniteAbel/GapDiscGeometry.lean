module

public import Cantor.InverseSpectral.InfiniteAbel.GreenLogDiscExtension
public import Cantor.InverseSpectral.InfiniteAbel.ActualGreenReferenceData

/-! # One actual gap disc avoids every other divisor pole

Disjointness of genuine complementary gaps, including their spectral
endpoints, supplies a common disc. Every Green potential with a node in
any other gap is genuinely harmonic there. The disc is independent of
the infinitely many divisor angles and nodes.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti UpperHalfPlane
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem closed_gap_node_not_other_gap {E : Set ℝ} {g h : ComplementaryGap E}
    (hne : g≠h) {p : ℝ} (hp : p∈Icc g.left g.right) : p∉h.carrier := by
  intro hh
  have hpE : p∉E := h.not_mem hh
  have hleft : g.left≠p := fun heq=>hpE (heq ▸ g.left_mem)
  have hright : p≠g.right := fun heq=>hpE (heq ▸ g.right_mem)
  have hpI : p∈g.carrier :=
    ⟨(lt_or_eq_of_le hp.1).resolve_right hleft,(lt_or_eq_of_le hp.2).resolve_right hright⟩
  exact hne (ComplementaryGap.eq_of_mem_inter hpI hh)

theorem exists_gap_disc_avoiding_other_nodes {E : Set ℝ} (g : ComplementaryGap E)
    {x : ℝ} (hx : x∈g.carrier) :
    ∃r : ℝ,0<r ∧ ball (x : ℂ) r⊆(realCarrier E)ᶜ ∧
      ∀h : ComplementaryGap E,h≠g → ∀p∈Icc h.left h.right,(p : ℂ)∉ball (x : ℂ) r := by
  have ho : IsOpen {z : ℂ|z.re∈g.carrier} := isOpen_Ioo.preimage Complex.continuous_re
  have hxS : (x : ℂ)∈{z : ℂ|z.re∈g.carrier} := by simpa only [mem_setOf_eq,ofReal_re] using hx
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp ho (x : ℂ) hxS
  refine ⟨r,hr,?_,?_⟩
  · intro z hz hE
    exact g.not_mem (hsub hz) hE.2
  · intro h hne p hp hpB
    have hpG : p∈g.carrier := by simpa only [mem_setOf_eq,ofReal_re] using hsub hpB
    exact closed_gap_node_not_other_gap hne hp hpG

theorem harmonic_originalGreen_on_node_free_disc {E : Set ℝ}
    (enum : ℕ≃ComplementaryGap E) (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
    (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
    (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    {kappa p : ℝ} (hk : 0<kappa) (hden : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1))
    {a : ℂ} {r : ℝ} (hdisc : ball a r⊆(realCarrier E)ᶜ) (hp : (p : ℂ)∉ball a r) :
    HarmonicOnNhd (originalDenjoyGreen D p) (ball a r) := by
  by_cases hpE : p∈E
  · have heq : originalDenjoyGreen D p=fun _=>0 := funext
      (fun z=>originalDenjoyGreen_zero_of_pole_mem enum D labels ha hb hmin hpE z)
    rw [heq]
    exact harmonicOnNhd_const 0
  · have hpΩ : (p : ℂ)∈(realCarrier E)ᶜ := fun h=>hpE h.2
    apply (harmonicOnNhd_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hden hpΩ).mono
    intro z hz
    refine ⟨hdisc hz,?_⟩
    intro heq
    change z=(p : ℂ) at heq
    exact hp (heq ▸ hz)

#print axioms closed_gap_node_not_other_gap
#print axioms exists_gap_disc_avoiding_other_nodes
#print axioms harmonic_originalGreen_on_node_free_disc

end Cantor.InverseSpectral.InfiniteAbel
