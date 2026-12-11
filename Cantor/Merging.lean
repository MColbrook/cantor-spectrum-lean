module

public import Cantor.Merging.Weighted

/-!
# The interval-merging lemma

This file proves Lemma 3.2 of Matthew J. Colbrook's supplied manuscript, with
its exact logarithmic exponent. Input and output members are actual bounded
nonempty open intervals, identified by their endpoints. `Interval.gap` is the
ordinary distance between intervals in its endpoint form; pointwise distance
inequalities are also included in the conclusion.

The algorithm uses weights to count original intervals and repeatedly merges
a violating pair. Intermediate intervals may overlap, which makes it
unnecessary to merge intervening members explicitly. The number of weighted
members strictly decreases, and separation of the final family implies its
pairwise disjointness. No hypothesis is added to the manuscript's lemma and
no real-power exponent is rounded or replaced.
-/

public section

noncomputable section

namespace Cantor.Merging

open Set

/-- Full interval-merging lemma, including the cardinality, both covering
directions, exact separation, actual pointwise distances, disjointness, and
the exact total-length cost. The theorem also permits `M=0` for empty input. -/
theorem merging (S : Finset Interval) {M : ℕ} {δ τ : ℝ}
    (hcard : S.card ≤ M) (hδ : 0 < δ) (hτ : 1 ≤ τ)
    (hlen : ∀ I ∈ S, I.length ≤ δ) :
    ∃ G : Finset Interval,
      G.card ≤ M ∧
      (∀ I ∈ S, ∃ J ∈ G, I.carrier ⊆ J.carrier) ∧
      (∀ J ∈ G, ∃ I ∈ S, I.carrier ⊆ J.carrier) ∧
      (∀ I ∈ G, ∀ J ∈ G, I ≠ J → τ*min I.length J.length ≤ I.gap J) ∧
      (∀ I ∈ G, ∀ J ∈ G, I ≠ J →
        ∀ x ∈ I.carrier, ∀ y ∈ J.carrier, τ*min I.length J.length ≤ dist x y) ∧
      (∀ I ∈ G, ∀ J ∈ G, I ≠ J → Disjoint I.carrier J.carrier) ∧
      (∑ I ∈ G, I.length) ≤ δ*(M:ℝ)^exponent τ := by
  classical
  let lift : Interval → WeightedInterval := fun I => ⟨I,1,by decide⟩
  let W := S.image lift
  have hWcard : W.card ≤ S.card := Finset.card_image_le
  have hboundW : ∀ I ∈ W, I.interval.length ≤ δ*(I.weight:ℝ)^exponent τ := by
    intro I hI
    obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hI
    simpa only [lift, Nat.cast_one, Real.one_rpow, mul_one] using hlen J hJ
  obtain ⟨T,hTcard,hTcover,hTsupport,hTsep,hTcost⟩ :=
    weighted_merging hδ hτ W.card W rfl hboundW
  let G := T.image WeightedInterval.interval
  have hGcard : G.card ≤ M :=
    Finset.card_image_le.trans (hTcard.trans (hWcard.trans hcard))
  have hcover : ∀ I ∈ S, ∃ J ∈ G, I.carrier ⊆ J.carrier := by
    intro I hI
    obtain ⟨K,hK,hIK⟩ := hTcover (lift I) (Finset.mem_image_of_mem lift hI)
    exact ⟨K.interval,Finset.mem_image_of_mem WeightedInterval.interval hK,hIK⟩
  have hsupport : ∀ J ∈ G, ∃ I ∈ S, I.carrier ⊆ J.carrier := by
    intro J hJ
    obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨L,hL,hLK⟩ := hTsupport K hK
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hL
    exact ⟨I,hI,hLK⟩
  have hsep : ∀ I ∈ G, ∀ J ∈ G, I ≠ J → τ*min I.length J.length ≤ I.gap J := by
    intro I hI J hJ hIJ
    obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hJ
    apply hTsep K hK L hL
    intro hKL
    exact hIJ (congrArg WeightedInterval.interval hKL)
  have hweight : (∑ I ∈ W, (I.weight:ℝ)) ≤ (M:ℝ) := by
    calc
      (∑ I ∈ W, (I.weight:ℝ)) = ∑ _I ∈ W, (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro I hI
        obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hI
        simp only [lift, Nat.cast_one]
      _ = (W.card:ℝ) := by simp
      _ ≤ M := by exact_mod_cast hWcard.trans hcard
  refine ⟨G,hGcard,hcover,hsupport,hsep,?_,?_,?_⟩
  · intro I hI J hJ hIJ x hx y hy
    exact (hsep I hI J hJ hIJ).trans (Interval.gap_le_dist hx hy)
  · exact fun I hI J hJ hIJ => Interval.disjoint_of_separated hτ (hsep I hI J hJ hIJ)
  · calc
      (∑ I ∈ G, I.length) ≤ ∑ I ∈ T, I.interval.length :=
        Finset.sum_image_le_of_nonneg (fun I _ => I.length_nonneg)
      _ ≤ δ*(∑ I ∈ W, (I.weight:ℝ))^exponent τ := hTcost
      _ ≤ δ*(M:ℝ)^exponent τ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
          hweight (by linarith [exponent_ge_one hτ])) hδ.le

#print axioms merging

end Cantor.Merging
