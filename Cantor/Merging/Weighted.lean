module

public import Cantor.Merging.Interval
public import Cantor.Merging.Power
public import Lean.Elab.Tactic.Omega

/-!
# Termination and invariant of the interval-merging procedure

Weights count original intervals. Every bad pair is replaced by its open
convex hull with the sum of its weights. The proof does not require disjoint
intermediate intervals: final separation implies disjointness. Thus replacing
only the bad pair, instead of all intervening intervals, is sufficient and
preserves the manuscript's exact cost.
-/

public section

noncomputable section

namespace Cantor.Merging

open Set

structure WeightedInterval where
  interval : Interval
  weight : ℕ
  positive : 0 < weight

namespace WeightedInterval

@[expose] def merge (I J : WeightedInterval) : WeightedInterval where
  interval := I.interval.hull J.interval
  weight := I.weight+J.weight
  positive := Nat.add_pos_left I.positive J.weight

theorem merge_bound_aux {I J : WeightedInterval} {δ τ : ℝ}
    (hδ : 0 < δ) (hτ : 1 ≤ τ) (hJI : J.weight ≤ I.weight)
    (hI : I.interval.length ≤ δ*(I.weight:ℝ)^exponent τ)
    (hJ : J.interval.length ≤ δ*(J.weight:ℝ)^exponent τ)
    (hgap : I.interval.gap J.interval < τ*min I.interval.length J.interval.length) :
    (I.merge J).interval.length ≤ δ*((I.merge J).weight:ℝ)^exponent τ := by
  have hτ0 : 0 ≤ τ := by linarith
  have hg : I.interval.gap J.interval ≤ τ*(δ*(J.weight:ℝ)^exponent τ) :=
    hgap.le.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hτ0).trans
      (mul_le_mul_of_nonneg_left hJ hτ0))
  have hpower := exponent_merge_le hτ (by exact_mod_cast J.positive : (0:ℝ)<J.weight)
    (by exact_mod_cast hJI : (J.weight:ℝ)≤I.weight)
  calc
    (I.merge J).interval.length ≤ I.interval.length+J.interval.length+
        I.interval.gap J.interval := I.interval.length_hull_le J.interval
    _ ≤ δ*(I.weight:ℝ)^exponent τ + δ*(J.weight:ℝ)^exponent τ +
        τ*(δ*(J.weight:ℝ)^exponent τ) := add_le_add (add_le_add hI hJ) hg
    _ = δ*((I.weight:ℝ)^exponent τ+(τ+1)*(J.weight:ℝ)^exponent τ) := by ring
    _ ≤ δ*((I.weight:ℝ)+(J.weight:ℝ))^exponent τ :=
      mul_le_mul_of_nonneg_left hpower hδ.le
    _ = δ*((I.merge J).weight:ℝ)^exponent τ := by simp [merge]

theorem merge_bound {I J : WeightedInterval} {δ τ : ℝ}
    (hδ : 0 < δ) (hτ : 1 ≤ τ)
    (hI : I.interval.length ≤ δ*(I.weight:ℝ)^exponent τ)
    (hJ : J.interval.length ≤ δ*(J.weight:ℝ)^exponent τ)
    (hgap : I.interval.gap J.interval < τ*min I.interval.length J.interval.length) :
    (I.merge J).interval.length ≤ δ*((I.merge J).weight:ℝ)^exponent τ := by
  rcases le_total J.weight I.weight with hJI | hIJ
  · exact merge_bound_aux hδ hτ hJI hI hJ hgap
  · have hgap' : J.interval.gap I.interval <
        τ*min J.interval.length I.interval.length := by
      simpa only [Interval.gap_comm, min_comm] using hgap
    have h := merge_bound_aux hδ hτ hIJ hJ hI hgap'
    simpa only [merge, Interval.hull_comm, Nat.add_comm] using h

end WeightedInterval

/-- The weighted procedure terminates, retains both covering directions and
never exceeds the initial total weight's exact power budget. -/
theorem weighted_merging {δ τ : ℝ} (hδ : 0 < δ) (hτ : 1 ≤ τ) :
    ∀ n : ℕ, ∀ S : Finset WeightedInterval, S.card=n →
    (∀ I ∈ S, I.interval.length ≤ δ*(I.weight:ℝ)^exponent τ) →
    ∃ T : Finset WeightedInterval,
      T.card ≤ S.card ∧
      (∀ I ∈ S, ∃ J ∈ T, I.interval.carrier ⊆ J.interval.carrier) ∧
      (∀ J ∈ T, ∃ I ∈ S, I.interval.carrier ⊆ J.interval.carrier) ∧
      (∀ I ∈ T, ∀ J ∈ T, I ≠ J →
        τ*min I.interval.length J.interval.length ≤ I.interval.gap J.interval) ∧
      (∑ I ∈ T, I.interval.length) ≤ δ*(∑ I ∈ S, (I.weight:ℝ))^exponent τ := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hn hbound
    by_cases hsep : ∀ I ∈ S, ∀ J ∈ S, I ≠ J →
        τ*min I.interval.length J.interval.length ≤ I.interval.gap J.interval
    · refine ⟨S, le_rfl, ?_, ?_, hsep, ?_⟩
      · exact fun I hI => ⟨I,hI,Subset.rfl⟩
      · exact fun I hI => ⟨I,hI,Subset.rfl⟩
      · calc
          (∑ I ∈ S, I.interval.length) ≤ ∑ I ∈ S, δ*(I.weight:ℝ)^exponent τ :=
            Finset.sum_le_sum hbound
          _ = δ*(∑ I ∈ S, (I.weight:ℝ)^exponent τ) := (Finset.mul_sum ..).symm
          _ ≤ δ*(∑ I ∈ S, (I.weight:ℝ))^exponent τ :=
            mul_le_mul_of_nonneg_left
              (sum_power_le S (fun I => (I.weight:ℝ)) (exponent_ge_one hτ)
                (fun _ _ => Nat.cast_nonneg _)) hδ.le
    · push Not at hsep
      obtain ⟨I,hI,J,hJ,hIJ,hgap⟩ := hsep
      let R := (S.erase I).erase J
      let U := insert (I.merge J) R
      have hJ' : J ∈ S.erase I := Finset.mem_erase.mpr ⟨Ne.symm hIJ,hJ⟩
      have hcardI := Finset.card_erase_of_mem hI
      have hcardJ := Finset.card_erase_of_mem hJ'
      have hcardU : U.card < S.card := by
        have h := Finset.card_insert_le (I.merge J) R
        have hp := Finset.card_pos.mpr ⟨J,hJ'⟩
        dsimp [U,R] at *
        omega
      have hboundU : ∀ K ∈ U, K.interval.length ≤ δ*(K.weight:ℝ)^exponent τ := by
        intro K hK
        rcases Finset.mem_insert.mp hK with hK | hK
        · subst K
          exact WeightedInterval.merge_bound hδ hτ (hbound I hI) (hbound J hJ) hgap
        · exact hbound K (Finset.mem_erase.mp (Finset.mem_erase.mp hK).2).2
      have hweight : (∑ K ∈ U, (K.weight:ℝ)) ≤ ∑ K ∈ S, (K.weight:ℝ) := by
        have hsumI := Finset.sum_erase_add S (fun K : WeightedInterval => (K.weight:ℝ)) hI
        have hsumJ := Finset.sum_erase_add (S.erase I)
          (fun K : WeightedInterval => (K.weight:ℝ)) hJ'
        change (∑ K ∈ R, (K.weight:ℝ)) + (J.weight:ℝ) =
          ∑ K ∈ S.erase I, (K.weight:ℝ) at hsumJ
        by_cases hm : I.merge J ∈ R
        · rw [show U=R by exact Finset.insert_eq_of_mem hm]
          nlinarith [(Nat.cast_nonneg I.weight : (0:ℝ)≤I.weight),
            (Nat.cast_nonneg J.weight : (0:ℝ)≤J.weight)]
        · rw [show U=insert (I.merge J) R from rfl, Finset.sum_insert hm]
          simp only [WeightedInterval.merge, Nat.cast_add]
          linarith
      have hcover : ∀ K ∈ S, ∃ L ∈ U, K.interval.carrier ⊆ L.interval.carrier := by
        intro K hK
        by_cases hKI : K=I
        · subst K
          exact ⟨I.merge J,Finset.mem_insert_self ..,I.interval.subset_hull_left J.interval⟩
        by_cases hKJ : K=J
        · subst K
          exact ⟨I.merge J,Finset.mem_insert_self ..,I.interval.subset_hull_right J.interval⟩
        · refine ⟨K,Finset.mem_insert_of_mem ?_,Subset.rfl⟩
          exact Finset.mem_erase.mpr ⟨hKJ,Finset.mem_erase.mpr ⟨hKI,hK⟩⟩
      have hsupport : ∀ L ∈ U, ∃ K ∈ S, K.interval.carrier ⊆ L.interval.carrier := by
        intro L hL
        rcases Finset.mem_insert.mp hL with hL | hL
        · subst L
          exact ⟨I,hI,I.interval.subset_hull_left J.interval⟩
        · exact ⟨L,(Finset.mem_erase.mp (Finset.mem_erase.mp hL).2).2,Subset.rfl⟩
      obtain ⟨T,hTcard,hTcover,hTsupport,hTsep,hTcost⟩ :=
        ih U.card (by omega) U rfl hboundU
      refine ⟨T,hTcard.trans hcardU.le,?_,?_,hTsep,?_⟩
      · intro K hK
        obtain ⟨L,hL,hKL⟩ := hcover K hK
        obtain ⟨P,hP,hLP⟩ := hTcover L hL
        exact ⟨P,hP,hKL.trans hLP⟩
      · intro P hP
        obtain ⟨L,hL,hLP⟩ := hTsupport P hP
        obtain ⟨K,hK,hKL⟩ := hsupport L hL
        exact ⟨K,hK,hKL.trans hLP⟩
      · exact hTcost.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
            hweight (by linarith [exponent_ge_one hτ])) hδ.le)

#print axioms WeightedInterval.merge_bound
#print axioms weighted_merging

end Cantor.Merging
