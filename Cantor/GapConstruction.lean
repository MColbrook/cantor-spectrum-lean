module

public import Cantor.GapStage
public import Cantor.GapDensity
public import Cantor.CoverAsymptotics.RationalTargets

/-!
# Infinite recursive choice of the separated gaps

The finite-stage existence theorem is iterated along all rational target
intervals. All stage invariants of the resulting infinite gap sequence are
proved from those constructed stages. There is no assumption that a gap
sequence, a homogeneous set, or a nowhere-dense sum already exists.
-/

@[expose] public section

noncomputable section

namespace Cantor

open Set MeasureTheory Filter
open scoped Topology Pointwise

/-- The data and proved properties of an actually constructed finite stage. -/
structure ConstructedGapStage (D : Set ℝ) (F : Finset Merging.Interval)
    (n : ℕ) (epsilon : ℝ) where
  target : ℝ
  count : ℕ
  gaps : Finset Merging.Interval
  target_mem : target ∈ Ioo (rationalTargetLeft n) (rationalTargetRight n)
  count_pos : 1 ≤ count
  card_le : gaps.card ≤ count
  length_lt : (∑ I ∈ gaps, I.length) < epsilon
  unit_buffers : ∀ I ∈ gaps, 0 < I.left ∧ I.right < 1 ∧
    ((2:ℝ)^(n+5)*count)*I.length ≤ I.left ∧
    ((2:ℝ)^(n+5)*count)*I.length ≤ 1-I.right
  same_stage : ∀ I ∈ gaps, ∀ J ∈ gaps, I ≠ J →
    ((2:ℝ)^(n+5)*count)*min I.length J.length ≤ I.gap J
  old_stage : ∀ I ∈ gaps, ∀ J ∈ F,
    ((2:ℝ)^(n+5)*count)*I.length ≤ I.gap J
  omitted : target ∉ D + (gapRemaining F \ ⋃ I ∈ gaps, I.carrier)

theorem constructedGapStage_nonempty {D : Set ℝ} {M : ℕ → ℕ} {rho : ℕ → ℝ}
    (hDcompact : IsCompact D) (hDnonempty : D.Nonempty)
    (hcovers : IntervalCovers D M rho) (hM : ∀ j, 1 ≤ M j)
    (hrho : ∀ j, 0 < rho j)
    (hratio : Tendsto (fun j => Real.log (1/rho j) /
      (Real.log ((M j:ℝ)+1))^2) atTop atTop)
    (F : Finset Merging.Interval) (n : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Nonempty (ConstructedGapStage D F n epsilon) := by
  obtain ⟨t,ht,m,hm,G,hcard,hlen,hunit,hsame,hold,_hwitness,homit⟩ :=
    exists_gap_stage hDcompact hDnonempty hcovers hM hrho hratio F n
      (rationalTargetLeft_lt_right n) hepsilon
  exact ⟨⟨t,m,G,ht,hm,hcard,hlen,hunit,hsame,hold,homit⟩⟩

/-- The actual infinite separated-gap construction, with its exact stage
counts, exact separation coefficients, strict deletion budget, and omission
of one target in every rational interval from the final Minkowski sum. -/
theorem exists_separated_gap_construction {D : Set ℝ} {M : ℕ → ℕ} {rho : ℕ → ℝ}
    (hDcompact : IsCompact D) (hDnonempty : D.Nonempty)
    (hcovers : IntervalCovers D M rho) (hM : ∀ j, 1 ≤ M j)
    (hrho : ∀ j, 0 < rho j)
    (hratio : Tendsto (fun j => Real.log (1/rho j) /
      (Real.log ((M j:ℝ)+1))^2) atTop atTop)
    {gamma : ℝ} (hgamma : 0 < gamma) :
    ∃ S : SeparatedGapSequence, ∃ t : ℕ → ℝ, ∃ m : ℕ → ℕ,
      (∀ n, 1 ≤ m n) ∧
      (∀ n, (S.gaps n).card ≤ m n) ∧
      (∀ n, S.tau n = (2:ℝ)^(n+5)*m n) ∧
      (∀ n, (∑ I ∈ S.gaps n, I.length) < gamma/(2:ℝ)^(n+1)) ∧
      (∀ n, t n ∈ Ioo (rationalTargetLeft n) (rationalTargetRight n)) ∧
      (∀ n, t n ∉ D+S.remainder) := by
  classical
  let chooseStage : ∀ F : Finset Merging.Interval, ∀ n : ℕ,
      ConstructedGapStage D F n (gamma/(2:ℝ)^(n+1)) := fun F n =>
    Classical.choice (constructedGapStage_nonempty hDcompact hDnonempty hcovers hM hrho hratio F n
      (div_pos hgamma (pow_pos (by norm_num) _)))
  let F : ℕ → Finset Merging.Interval :=
    Nat.rec ∅ (fun n previous => previous ∪ (chooseStage previous n).gaps)
  let stage (n : ℕ) := chooseStage (F n) n
  have hFzero : F 0=∅ := rfl
  have hFsucc (n : ℕ) : F (n+1)=F n ∪ (stage n).gaps := rfl
  have hprior : ∀ n k, k<n → (stage k).gaps ⊆ F n := by
    intro n
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      rw [hFsucc]
      by_cases hkn : k<n
      · exact (ih k hkn).trans Finset.subset_union_left
      · have heq : k=n := by omega
        subst k
        exact Finset.subset_union_right
  have hprefix : ∀ n I, I ∈ F n → ∃ k<n, I ∈ (stage k).gaps := by
    intro n
    induction n with
    | zero =>
      intro I hI
      rw [hFzero] at hI
      exact False.elim (Finset.notMem_empty I hI)
    | succ n ih =>
      intro I hI
      rw [hFsucc] at hI
      rcases Finset.mem_union.mp hI with hI | hI
      · obtain ⟨k,hkn,hIk⟩ := ih I hI
        exact ⟨k,Nat.lt_succ_of_lt hkn,hIk⟩
      · exact ⟨n,Nat.lt_succ_self n,hI⟩
  let S : SeparatedGapSequence :=
    { gaps := fun n => (stage n).gaps
      tau := fun n => (2:ℝ)^(n+5)*(stage n).count
      tau_pos := by
        intro n
        exact mul_pos (pow_pos (by norm_num) _)
          (by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0<1) (stage n).count_pos))
      left_buffer := by
        intro n I hI
        exact ((stage n).unit_buffers I hI).2.2.1
      right_buffer := by
        intro n I hI
        exact ((stage n).unit_buffers I hI).2.2.2
      same_stage := by
        intro n I hI J hJ hIJ
        exact (stage n).same_stage I hI J hJ hIJ
      earlier_stage := by
        intro n k hkn I hI J hJ
        exact (stage n).old_stage I hI J (hprior n k hkn hJ) }
  have hremain : ∀ n, S.remainder ⊆ gapRemaining (F n) \ ⋃ I ∈ (stage n).gaps, I.carrier := by
    intro n x hx
    refine ⟨⟨hx.1,?_⟩,?_⟩
    · intro h
      obtain ⟨I,hI⟩ := mem_iUnion.mp h
      obtain ⟨hI,hxI⟩ := mem_iUnion.mp hI
      obtain ⟨k,_hkn,hIk⟩ := hprefix n I hI
      exact S.not_mem_gap hx hIk hxI
    · intro h
      obtain ⟨I,hI⟩ := mem_iUnion.mp h
      obtain ⟨hI,hxI⟩ := mem_iUnion.mp hI
      exact S.not_mem_gap hx hI hxI
  have homit : ∀ n, (stage n).target ∉ D+S.remainder := by
    intro n h
    obtain ⟨d,hd,x,hx,hdx⟩ := h
    exact (stage n).omitted ⟨d,hd,x,hremain n hx,hdx⟩
  exact ⟨S,(fun n => (stage n).target),(fun n => (stage n).count),
    (fun n => (stage n).count_pos),(fun n => (stage n).card_le),(fun _ => rfl),
    (fun n => (stage n).length_lt),(fun n => (stage n).target_mem),homit⟩

#print axioms constructedGapStage_nonempty
#print axioms exists_separated_gap_construction

end Cantor
