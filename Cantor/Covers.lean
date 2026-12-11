module

public import Cantor.Geometry
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Interval covers and null-set target selection

These are the measure-theoretic steps in the actual recursive construction of
Theorem 3.1 of Colbrook's supplied manuscript. Covers are finite families of
closed real intervals, with their actual endpoint lengths; singleton intervals
are allowed. Passing from any bounded interval to its closure preserves its
length and its covering property. No spectral or geometric existence statement
is assumed in these lemmas.
-/

public section

namespace Cantor

open Set MeasureTheory Filter
open scoped Pointwise Topology

/-- Covers by at most M(j) closed intervals of length at most rho(j).
This makes the interval-cover hypothesis of Theorem 3.1 explicit. -/
@[expose] def IntervalCovers (D : Set ℝ) (M : ℕ → ℕ) (rho : ℕ → ℝ) : Prop :=
  ∀ j, ∃ S : Finset (ℝ × ℝ), S.card ≤ M j ∧
    (∀ p ∈ S, p.1 ≤ p.2 ∧ p.2-p.1 ≤ rho j) ∧
    D ⊆ ⋃ p ∈ S, Icc p.1 p.2

/-- The Lebesgue measure of a finite interval cover is bounded by its total
count times its maximal length. -/
theorem volume_le_of_interval_cover {D : Set ℝ} {M : ℕ} {rho : ℝ}
    (hrho : 0 ≤ rho) (S : Finset (ℝ × ℝ)) (hcard : S.card ≤ M)
    (hlen : ∀ p ∈ S, p.2-p.1 ≤ rho)
    (hcover : D ⊆ ⋃ p ∈ S, Icc p.1 p.2) :
    volume D ≤ ENNReal.ofReal ((M:ℝ)*rho) := by
  classical
  calc
    volume D ≤ volume (⋃ p ∈ S, Icc p.1 p.2) := measure_mono hcover
    _ ≤ ∑ p ∈ S, volume (Icc p.1 p.2) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ S, ENNReal.ofReal rho := by
      apply Finset.sum_le_sum
      intro p hp
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal (hlen p hp)
    _ = ENNReal.ofReal ((S.card:ℝ)*rho) := by
      simp [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul]
    _ ≤ ENNReal.ofReal ((M:ℝ)*rho) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hrho

/-- If the count times the length of finite interval covers tends to zero,
the covered set is Lebesgue null. Compactness is not needed for this step. -/
theorem volume_eq_zero_of_interval_covers {D : Set ℝ} {M : ℕ → ℕ} {rho : ℕ → ℝ}
    (hcovers : IntervalCovers D M rho) (hrho : ∀ j, 0 ≤ rho j)
    (ht : Tendsto (fun j => (M j:ℝ)*rho j) atTop (𝓝 0)) : volume D = 0 := by
  have ht' : Tendsto (fun j => ENNReal.ofReal ((M j:ℝ)*rho j)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  apply le_antisymm _ zero_le
  apply ge_of_tendsto' ht'
  intro j
  obtain ⟨S, hcard, hlen, hcover⟩ := hcovers j
  exact volume_le_of_interval_cover (hrho j) S hcard (fun p hp => (hlen p hp).2) hcover

/-- Translation of a null set by one real number is null. This is proved
through translation invariance of actual Lebesgue measure. -/
theorem volume_add_singleton_eq_zero {D : Set ℝ} (hD : volume D = 0) (p : ℝ) :
    volume (D + {p}) = 0 := by
  have heq : D + {p} = (fun y : ℝ => -p+y) ⁻¹' D := by
    ext y
    constructor
    · rintro ⟨d, hd, z, hz, rfl⟩
      have hz' : z = p := mem_singleton_iff.mp hz
      subst z
      simpa using hd
    · intro hy
      exact ⟨-p+y, hy, p, mem_singleton p, by ring⟩
  rw [heq, measure_preimage_add, hD]

/-- A finite union of translates of a null set is null. -/
theorem volume_add_finset_eq_zero {D : Set ℝ} (hD : volume D = 0) (P : Finset ℝ) :
    volume (D + (P : Set ℝ)) = 0 := by
  classical
  have heq : D + (P : Set ℝ) = ⋃ p ∈ P, D + {p} := by
    ext y
    constructor
    · rintro ⟨d, hd, p, hp, hdp⟩
      exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, ⟨d, hd, p, mem_singleton p, hdp⟩⟩⟩
    · intro hy
      obtain ⟨p, hp⟩ := mem_iUnion.mp hy
      obtain ⟨hp, d, hd, z, hz, hdz⟩ := mem_iUnion.mp hp
      have hz' : z = p := mem_singleton_iff.mp hz
      subst z
      exact ⟨d, hd, p, hp, hdz⟩
  rw [heq]
  apply le_antisymm _ zero_le
  calc
    volume (⋃ p ∈ P, D+{p}) ≤ ∑ p ∈ P, volume (D+{p}) := measure_biUnion_finset_le _ _
    _ = 0 := by simp [hD]

/-- Every nonempty real open interval contains a target outside D+P when D
is null and P is finite. This is the target choice at each recursive stage. -/
theorem exists_target_avoiding_endpoints {D : Set ℝ} (hD : volume D = 0)
    (P : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, t ∉ D + (P : Set ℝ) := by
  by_contra hnone
  have hsub : Ioo a b ⊆ D + (P : Set ℝ) := by
    intro t ht
    by_contra hnot
    exact hnone ⟨t, ht, hnot⟩
  have hv := measure_mono (μ := volume) hsub
  rw [Real.volume_Ioo, volume_add_finset_eq_zero hD P] at hv
  exact (not_lt_of_ge hv) (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))

end Cantor
