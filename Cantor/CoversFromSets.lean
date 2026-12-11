module

public import Cantor.Covers

/-!
# Closing arbitrary bounded covering sets into interval covers

This removes any choice of open, closed or half-open interval convention from
the geometric theorem's hypotheses. Even arbitrary bounded sets of diameter
at most rho can be replaced by closed intervals of the same diameter, with no
increase in the number of covering members.
-/

@[expose] public section

namespace Cantor

open Set

theorem closed_interval_cover_of_bounded_sets {D : Set ℝ} {M : ℕ} {rho : ℝ}
    (S : Finset (Set ℝ)) (hcard : S.card ≤ M)
    (hbound : ∀ A ∈ S, Bornology.IsBounded A ∧ Metric.diam A ≤ rho)
    (hcover : D ⊆ ⋃ A ∈ S, A) :
    ∃ C : Finset (ℝ × ℝ), C.card ≤ M ∧
      (∀ p ∈ C, p.1 ≤ p.2 ∧ p.2-p.1 ≤ rho) ∧ D ⊆ ⋃ p ∈ C, Icc p.1 p.2 := by
  classical
  let F := S.filter Set.Nonempty
  let hull : Set ℝ → ℝ × ℝ := fun A => (sInf A,sSup A)
  let C := F.image hull
  refine ⟨C, Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hcard), ?_, ?_⟩
  · intro p hp
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hp
    have hAS := (Finset.mem_filter.mp hA).1
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hA).2
    have hb := (hbound A hAS).1
    refine ⟨(csInf_le hb.bddBelow hx).trans (le_csSup hb.bddAbove hx), ?_⟩
    change sSup A-sInf A ≤ rho
    rw [← Real.diam_eq hb]
    exact (hbound A hAS).2
  · intro x hx
    obtain ⟨A,hA⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hAS,hxA⟩ := mem_iUnion.mp hA
    have hb := (hbound A hAS).1
    refine mem_iUnion.mpr ⟨hull A, mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨A,Finset.mem_filter.mpr ⟨hAS,⟨x,hxA⟩⟩,rfl⟩
    · exact ⟨csInf_le hb.bddBelow hxA,le_csSup hb.bddAbove hxA⟩

/-- Conversion for an entire sequence of bounded-set covers, preserving each
count and length bound exactly. In particular it covers every interval type
allowed in the paper. -/
theorem intervalCovers_of_bounded_set_covers {D : Set ℝ} {M : ℕ → ℕ} {rho : ℕ → ℝ}
    (hcovers : ∀ j, ∃ S : Finset (Set ℝ), S.card ≤ M j ∧
      (∀ A ∈ S, Bornology.IsBounded A ∧ Metric.diam A ≤ rho j) ∧ D ⊆ ⋃ A ∈ S, A) :
    IntervalCovers D M rho := by
  intro j
  obtain ⟨S,hcard,hbound,hcover⟩ := hcovers j
  exact closed_interval_cover_of_bounded_sets S hcard hbound hcover

#print axioms closed_interval_cover_of_bounded_sets
#print axioms intervalCovers_of_bounded_set_covers

end Cantor
