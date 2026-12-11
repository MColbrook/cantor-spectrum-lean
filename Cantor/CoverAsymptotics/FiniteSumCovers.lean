module

public import Cantor.Covers
public import Cantor.CoverAsymptotics
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Covers of repeated Minkowski sums

This is the finite-cover step following Proposition 2.1 in the manuscript.
The repeated sum below is genuine repeated Minkowski addition, not scalar
dilation. Endpoint-sum covers have the exact count M^k and length k·rho.
-/

@[expose] public section

namespace Cantor

open Set
open scoped Pointwise Topology BigOperators

/-- The sum of k copies of a subset of ℝ; zero copies give {0}. This is not
the image of the set under scalar multiplication by k. -/
def minkowskiCopies : ℕ → Set ℝ → Set ℝ
  | 0, _ => {0}
  | k+1, A => minkowskiCopies k A + A

noncomputable def addIntervalEndpoints (p q : ℝ × ℝ) : ℝ × ℝ :=
  (p.1+q.1,p.2+q.2)

/-- Adding two finite interval covers multiplies their maximal counts and
adds their maximal interval lengths. All containment claims are literal. -/
theorem intervalCovers_add {D E : Set ℝ} {M N : ℕ → ℕ} {rho sigma : ℕ → ℝ}
    (hD : IntervalCovers D M rho) (hE : IntervalCovers E N sigma) :
    IntervalCovers (D+E) (fun j => M j*N j) (fun j => rho j+sigma j) := by
  classical
  intro j
  obtain ⟨S, hScard, hSlen, hScover⟩ := hD j
  obtain ⟨T, hTcard, hTlen, hTcover⟩ := hE j
  let U := (S.product T).image (fun pq => addIntervalEndpoints pq.1 pq.2)
  refine ⟨U, ?_, ?_, ?_⟩
  · calc
      U.card ≤ (S.product T).card := Finset.card_image_le
      _ = S.card*T.card := Finset.card_product _ _
      _ ≤ M j*N j := Nat.mul_le_mul hScard hTcard
  · intro u hu
    obtain ⟨⟨p,q⟩, hpq, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
    have hp' := hSlen p hp
    have hq' := hTlen q hq
    dsimp [addIntervalEndpoints]
    exact ⟨by linarith [hp'.1,hq'.1], by linarith [hp'.2,hq'.2]⟩
  · rintro x ⟨d, hd, e, he, rfl⟩
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hScover hd)
    obtain ⟨hp, hdp⟩ := mem_iUnion.mp hp
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hTcover he)
    obtain ⟨hq, heq⟩ := mem_iUnion.mp hq
    refine mem_iUnion.mpr ⟨addIntervalEndpoints p q, mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩,rfl⟩
    · dsimp [addIntervalEndpoints]
      exact ⟨by linarith [hdp.1,heq.1], by linarith [hdp.2,heq.2]⟩

/-- The exact cover bound for k copies: M^k intervals of length k·rho. -/
theorem intervalCovers_minkowskiCopies {D : Set ℝ} {M : ℕ → ℕ} {rho : ℕ → ℝ}
    (hD : IntervalCovers D M rho) (k : ℕ) :
    IntervalCovers (minkowskiCopies k D) (fun j => M j^k) (fun j => (k:ℝ)*rho j) := by
  classical
  induction k with
  | zero =>
    intro j
    refine ⟨{(0,0)}, by simp, ?_, ?_⟩
    · intro p hp
      have hp' : p=(0,0) := Finset.mem_singleton.mp hp
      subst p
      simp
    · intro x hx
      have hx' : x=0 := hx
      subst x
      simp
  | succ k ih =>
    simpa only [minkowskiCopies, pow_succ, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul] using intervalCovers_add ih hD

theorem zero_mem_minkowskiCopies {D : Set ℝ} (hD : 0 ∈ D) (k : ℕ) :
    0 ∈ minkowskiCopies k D := by
  induction k with
  | zero => exact mem_singleton 0
  | succ k ih => exact ⟨0,ih,0,hD,by simp⟩

theorem isCompact_minkowskiCopies {D : Set ℝ} (hD : IsCompact D) (k : ℕ) :
    IsCompact (minkowskiCopies k D) := by
  induction k with
  | zero => exact isCompact_singleton
  | succ k ih => exact ih.add hD

theorem nonnegative_minkowskiCopies {D : Set ℝ} (hD : D ⊆ Ici 0) (k : ℕ) :
    minkowskiCopies k D ⊆ Ici 0 := by
  induction k with
  | zero => intro x hx; simpa [minkowskiCopies] using hx.ge
  | succ k ih =>
    rintro x ⟨a,ha,b,hb,rfl⟩
    have ha0 : 0 ≤ a := ih ha
    have hb0 : 0 ≤ b := hD hb
    exact add_nonneg ha0 hb0

/-- The recursive repeated Minkowski sum is exactly the set of sums of k
elements of D, including the empty sum for k=0. -/
theorem mem_minkowskiCopies_iff {D : Set ℝ} {x : ℝ} (k : ℕ) :
    x ∈ minkowskiCopies k D ↔
      ∃ v : Fin k → ℝ, (∀ i, v i ∈ D) ∧ ∑ i, v i = x := by
  induction k generalizing x with
  | zero =>
    constructor
    · intro hx
      have hx0 : x=0 := hx
      subst x
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
    · rintro ⟨v,hv,hsum⟩
      simpa [minkowskiCopies] using hsum.symm
  | succ k ih =>
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      obtain ⟨v,hv,hsum⟩ := ih.mp ha
      refine ⟨Fin.cons b v, ?_, ?_⟩
      · intro i
        exact Fin.cases hb (fun j => hv j) i
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hsum]
        ring
    · rintro ⟨v,hv,hsum⟩
      refine ⟨∑ i : Fin k, v i.succ, ih.mpr ⟨fun i => v i.succ, fun i => hv i.succ, rfl⟩,
        v 0,hv 0,?_⟩
      rw [Fin.sum_univ_succ] at hsum
      linarith

/-- The finite sum has exactly the rounded count and scale from the paper
when its input cover has lengths 2 exp(−√T). -/
theorem thin_minkowskiCopies_covers {K : Set ℝ} {c : ℝ} {T : ℕ → ℝ}
    (hK : IntervalCovers K (fun j => ⌈c*T j⌉₊)
      (fun j => 2*Real.exp (-Real.sqrt (T j)))) (k : ℕ) :
    IntervalCovers (minkowskiCopies k K)
      (fun j => thinCoverCount c k (T j)) (fun j => thinCoverScale k (T j)) := by
  simpa only [thinCoverCount, thinCoverScale, mul_comm, mul_left_comm, mul_assoc] using
    intervalCovers_minkowskiCopies hK k

/-- Omitting finitely many initial covers gives all domains and the exact
divergent ratio required by the geometric theorem, simultaneously. -/
theorem exists_admissible_thin_copies_covers {K : Set ℝ} {c : ℝ} (hc : 0 < c)
    {T : ℕ → ℝ} (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hK : IntervalCovers K (fun j => ⌈c*T j⌉₊)
      (fun j => 2*Real.exp (-Real.sqrt (T j)))) {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ,
      IntervalCovers (minkowskiCopies k K)
        (fun j => thinCoverCount c k (T (j+N)))
        (fun j => thinCoverScale k (T (j+N))) ∧
      (∀ j, 1 ≤ thinCoverCount c k (T (j+N))) ∧
      (∀ j, 0 < thinCoverScale k (T (j+N)) ∧ thinCoverScale k (T (j+N)) < 1) ∧
      Filter.Tendsto (fun j => Real.log (1/thinCoverScale k (T (j+N))) /
        (Real.log ((thinCoverCount c k (T (j+N)) : ℝ)+1))^2)
        Filter.atTop Filter.atTop := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (thin_cover_eventually_admissible hc hk hT)
  have hshift : Filter.Tendsto (fun j : ℕ => j+N) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [Filter.eventually_ge_atTop b] with j hj
    exact hj.trans (Nat.le_add_right j N)
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · intro j
    exact thin_minkowskiCopies_covers hK k (j+N)
  · intro j
    exact (hN (j+N) (Nat.le_add_left N j)).1
  · intro j
    exact (hN (j+N) (Nat.le_add_left N j)).2
  · simpa only [Function.comp_def] using
      (thin_covering_ratio_tendsto_atTop hc hk hT).comp hshift

#print axioms intervalCovers_add
#print axioms intervalCovers_minkowskiCopies
#print axioms zero_mem_minkowskiCopies
#print axioms isCompact_minkowskiCopies
#print axioms nonnegative_minkowskiCopies
#print axioms mem_minkowskiCopies_iff
#print axioms thin_minkowskiCopies_covers
#print axioms exists_admissible_thin_copies_covers

end Cantor
