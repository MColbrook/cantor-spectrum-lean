module

public import Cantor.Operators.FiniteBandSigns
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Actual finite bands have no isolated endpoints -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Filter Set
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem finiteBands_subset_of_closed_contains_strict {C : Set ℝ} (hC : IsClosed C)
    (hstrict : ∀ E : ℝ, 0<E → (∀ j, E<D.left j ∨ D.right j<E) → E∈C) :
    D.finiteBands⊆C := by
  intro E hE
  have hE0 : 0≤E := hE.1
  have hy : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hypos (n : ℕ) : 0<1/((n:ℝ)+1) := by positivity
  have hpairs (j : Fin N) : E≤D.left j ∨ D.right j≤E := by
    rcases le_or_gt E (D.left j) with h | h
    · exact Or.inl h
    · exact Or.inr (le_of_not_gt (fun hright => hE.2 (mem_iUnion.mpr ⟨j,h,hright⟩)))
  have hright : (∀ j, E<D.left j ∨ D.right j≤E) → E∈C := by
    intro hg
    have hlim : Tendsto (fun n : ℕ => E+1/((n:ℝ)+1)) atTop (𝓝 E) := by
      simpa only [add_zero] using tendsto_const_nhds.add hy
    have hgp : ∀ᶠ n : ℕ in atTop, ∀ j, E+1/((n:ℝ)+1)<D.left j ∨ D.right j<E+1/((n:ℝ)+1) := by
      apply Filter.eventually_all.mpr
      intro j
      rcases hg j with h | h
      · exact (hlim.eventually_lt_const h).mono (fun n hn => Or.inl hn)
      · exact Filter.Eventually.of_forall (fun n => Or.inr (by linarith [hypos n]))
    apply hC.mem_of_tendsto hlim
    exact hgp.mono (fun n hn => hstrict _ (by linarith [hE0,hypos n]) hn)
  have hleft : 0<E → (∀ j, E≤D.left j ∨ D.right j<E) → E∈C := by
    intro hpos hg
    have hlim : Tendsto (fun n : ℕ => E-1/((n:ℝ)+1)) atTop (𝓝 E) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hy
    have hgp : ∀ᶠ n : ℕ in atTop, ∀ j, E-1/((n:ℝ)+1)<D.left j ∨ D.right j<E-1/((n:ℝ)+1) := by
      apply Filter.eventually_all.mpr
      intro j
      rcases hg j with h | h
      · exact Filter.Eventually.of_forall (fun n => Or.inl (by linarith [hypos n]))
      · exact (hlim.eventually_const_lt h).mono (fun n hn => Or.inr hn)
    apply hC.mem_of_tendsto hlim
    filter_upwards [hlim.eventually_const_lt hpos,hgp] with n hn hng
    exact hstrict _ hn hng
  by_cases hzero : E=0
  · apply hright
    exact fun j => Or.inl (by simpa [hzero] using D.left_pos j)
  · by_cases hedge : ∃ k, E=D.right k
    · obtain ⟨k,hk⟩ := hedge
      have hno : ∀ j, E≠D.left j := by
        intro j hj
        rcases lt_trichotomy j k with h | rfl | h
        · have hs := D.separated j k h
          linarith [D.width_pos j,D.width_pos k]
        · linarith [D.width_pos j]
        · have hs := D.separated k j h
          linarith
      apply hright
      intro j
      rcases hpairs j with h | h
      · exact Or.inl (lt_of_le_of_ne h (hno j))
      · exact Or.inr h
    · apply hleft (lt_of_le_of_ne hE0 (Ne.symm hzero))
      intro j
      rcases hpairs j with h | h
      · exact Or.inl h
      · exact Or.inr (lt_of_le_of_ne h (by intro heq; exact hedge ⟨j,heq.symm⟩))

end Cantor.InverseSpectral.Realization.FiniteGapData

#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.finiteBands_subset_of_closed_contains_strict
