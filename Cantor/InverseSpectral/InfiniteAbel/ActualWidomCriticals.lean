module

public import Cantor.InverseSpectral.InfiniteAbel.PhysicalCriticalEnumeration

/-! # The complete genuine Green-critical enumeration and Widom sum

The selected actual per-gap Green maxima now enumerate all critical
points, with no repetitions. The previously proved bound on their values
therefore is a sum over all actual critical points, rather than a sum
over a possibly incomplete selection. Its ordinary finite-prefix and
critical-root convergence premises are discharged by the original-data
construction elsewhere; no Widom or critical-classification premise is
used here.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem injective_negativePoleGreenReference :
    Function.Injective (negativePoleGreenReference enum D labels ha hb hE hmin hU hk hk1 hden) := by
  intro i j heq
  apply enum.injective
  by_contra hne
  have hi := (negativePoleGreenReference_spec enum D labels ha hb hE hmin hU hk hk1 hden i).1
  have hj := (negativePoleGreenReference_spec enum D labels ha hb hE hmin hU hk hk1 hden j).1
  rw [← heq] at hj
  exact Set.disjoint_left.mp (ComplementaryGap.pairwise_disjoint hne) hi hj

theorem range_negativePoleGreenReference :
    Set.range (fun j => (negativePoleGreenReference enum D labels ha hb hE hmin hU hk hk1 hden j : ℂ)) =
      {q : ℂ | q∈(realCarrier E)ᶜ ∧ q≠-1 ∧
        fderiv ℝ (originalDenjoyGreen D (-1)) q=0} := by
  ext q
  constructor
  · rintro ⟨j,rfl⟩
    have hs := negativePoleGreenReference_spec enum D labels ha hb hE hmin hU hk hk1 hden j
    refine ⟨fun h=>(enum j).not_mem hs.1 h.2,?_,hs.2.2.2⟩
    intro heq
    have hr := congrArg Complex.re heq
    simp only [ofReal_re,neg_re,one_re] at hr
    have h0 := (hmin.2 (enum j).left_mem).trans hs.1.1.le
    linarith
  · rintro ⟨hq,hp,hd⟩
    obtain ⟨j,hj⟩ := exists_reference_of_physicalGreen_critical enum D labels ha hb hE hmin hU hk hk1 hden hq hp hd
    exact ⟨j,hj.symm⟩

theorem actual_widom_critical_enumeration {G : ℝ}
    (hG : ∀ n, (∑ j : Fin n, ((D n).right j-(D n).left j)) ≤ G)
    {s : ℕ → ℕ} (hs : StrictMono s) {c : ℕ → ℝ}
    (hroot : ∀ j, Tendsto (fun n => extendedCriticalRoot D labels
      (fun i => (enum i).left) (s n) j) atTop (𝓝 (c j))) :
    Function.Injective (negativePoleGreenReference enum D labels ha hb hE hmin hU hk hk1 hden) ∧
      Set.range (fun j => (negativePoleGreenReference enum D labels ha hb hE hmin hU hk hk1 hden j : ℂ)) =
        {q : ℂ | q∈(realCarrier E)ᶜ ∧ q≠-1 ∧
          fderiv ℝ (originalDenjoyGreen D (-1)) q=0} ∧
      Summable (fun j => originalDenjoyGreen D (-1)
        (negativePoleGreenReference enum D labels ha hb hE hmin hU hk hk1 hden j : ℂ)) := by
  exact ⟨injective_negativePoleGreenReference enum D labels ha hb hE hmin hU hk hk1 hden,
    range_negativePoleGreenReference enum D labels ha hb hE hmin hU hk hk1 hden,
    summable_actual_green_critical_values enum D labels ha hb hE hmin hU hk hk1 hden hG hs hroot⟩

#print axioms injective_negativePoleGreenReference
#print axioms range_negativePoleGreenReference
#print axioms actual_widom_critical_enumeration

end Cantor.InverseSpectral.InfiniteAbel
