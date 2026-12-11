module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Perfect
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Geometric steps of the final assembly

These are supporting results from the final proof of Theorem 1.1 of Matthew J.
Colbrook, *Cantor spectrum near the bottom and a spectral half-line for Bohr
almost-periodic Schrödinger operators* (21 November 2026). They do not construct
the sets D and B, or any potential or Schrödinger operator.

Set addition is ordinary Minkowski addition. Local density uses actual Lebesgue
measure. We reuse Mathlib's compact-set addition, monotonicity of measure,
translation invariance of Lebesgue measure, and neighborhood characterization of
perfect sets. See ATTRIBUTION.md for source modules and authors.
-/

public section

namespace Cantor

open Set MeasureTheory
open scoped Pointwise Topology

/-- A nonnegative spectrum with zero, added to B and a half-line, has exactly
the clipped low-energy sum and the half-line. This is set algebra, not a
spectral theorem for operators. -/
theorem halfLine_sum_identity {A B : Set ℝ}
    (hA : A ⊆ Ici 0) (hA0 : 0 ∈ A) (hB : B ⊆ Icc 0 1) :
    A + (B ∪ Ici 1) = (((A ∩ Icc 0 1) + B) ∩ Icc 0 1) ∪ Ici 1 := by
  ext x
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    by_cases hx : 1 ≤ a + b
    · exact Or.inr hx
    · left
      have hbB : b ∈ B := by
        rcases hb with hb | hb
        · exact hb
        · have ha0 : 0 ≤ a := hA ha
          have hb1 : 1 ≤ b := hb
          exact False.elim (hx (by linarith))
      have ha0 : 0 ≤ a := hA ha
      have hb0 : 0 ≤ b := (hB hbB).1
      exact ⟨⟨a, ⟨ha, ⟨ha0, by linarith⟩⟩, b, hbB, rfl⟩,
        ⟨by linarith, by linarith⟩⟩
  · rintro (hx | hx)
    · rcases hx.1 with ⟨a, ha, b, hb, hab⟩
      exact ⟨a, ha.1, b, Or.inl hb, hab⟩
    · exact ⟨0, hA0, x, Or.inr hx, zero_add x⟩

/-- Zero in D ensures that B survives clipping the Minkowski sum to [0,1]. -/
theorem base_subset_clipped_sum {D B : Set ℝ} (hD0 : 0 ∈ D)
    (hB : B ⊆ Icc 0 1) : B ⊆ (D + B) ∩ Icc 0 1 := by
  intro b hb
  exact ⟨⟨0, hD0, b, hb, zero_add b⟩, hB hb⟩

/-- Compactness and nowhere density pass to the clipped sum. -/
theorem clipped_sum_topology {D B : Set ℝ} (hD : IsCompact D)
    (hB : IsCompact B) (hND : IsNowhereDense (D + B)) :
    IsCompact ((D + B) ∩ Icc 0 1) ∧ IsNowhereDense ((D + B) ∩ Icc 0 1) := by
  exact ⟨(hD.add hB).inter_right isClosed_Icc, hND.mono inter_subset_left⟩

/-- The two-case local-density argument at the end of the paper. The factor
1/2 preserves the endpoints after clipping. In the paper κ = 7/16. -/
theorem clipped_sum_density {D B : Set ℝ} {κ : ℝ}
    (hD : D ⊆ Ici 0) (hD0 : 0 ∈ D) (hB : B ⊆ Icc 0 1) (hB1 : 1 ∈ B)
    (hden : ∀ b ∈ B, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (κ * r) ≤ volume (B ∩ Ioo (b-r) (b+r))) :
    ∀ c ∈ (D + B) ∩ Icc 0 1, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal ((κ / 2) * r) ≤
        volume (((D + B) ∩ Icc 0 1) ∩ Ioo (c-r) (c+r)) := by
  intro c hc r hr hr1
  have hr2 : 0 < r / 2 := by linarith
  have hr21 : r / 2 ≤ 1 := by linarith
  have hbase := base_subset_clipped_sum hD0 hB
  by_cases hcase : c ≤ 1 - r / 2
  · rcases hc.1 with ⟨a, ha, b, hb, hab⟩
    have hsub : B ∩ Ioo (b-r/2) (b+r/2) ⊆
        (fun y : ℝ => a+y) ⁻¹'
          (((D+B) ∩ Icc 0 1) ∩ Ioo (c-r) (c+r)) := by
      intro y hy
      have ha0 : 0 ≤ a := hD ha
      have hy0 : 0 ≤ y := (hB hy.1).1
      refine ⟨⟨⟨a, ha, y, hy.1, rfl⟩, ⟨by linarith, ?_⟩⟩, ?_⟩
      · have := hy.2.2
        linarith
      · constructor <;> linarith [hy.2.1, hy.2.2]
    have hm := (hden b hb (r/2) hr2 hr21).trans (measure_mono hsub)
    rw [measure_preimage_add] at hm
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using hm
  · have hsub : B ∩ Ioo (1-r/2) (1+r/2) ⊆
        (((D+B) ∩ Icc 0 1) ∩ Ioo (c-r) (c+r)) := by
      intro y hy
      refine ⟨hbase hy.1, ?_⟩
      have hy1 := (hB hy.1).2
      constructor <;> linarith [hy.2.1, hc.2.2]
    have hm := (hden 1 hB1 (r/2) hr2 hr21).trans (measure_mono hsub)
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using hm

/-- A closed subset of the line with a strictly positive local linear density
at all its points is perfect. There is no nonemptiness assumption here;
nonemptiness is checked separately for a Cantor set. -/
theorem perfect_of_local_density {C : Set ℝ} {κ : ℝ} (hC : IsClosed C)
    (hκ : 0 < κ)
    (hden : ∀ x ∈ C, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (κ*r) ≤ volume (C ∩ Ioo (x-r) (x+r))) : Perfect C := by
  refine ⟨hC, preperfect_iff_nhds.mpr ?_⟩
  intro x hx U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let r := min ε 1
  have hr : 0 < r := lt_min hε (by norm_num)
  have hrε : r ≤ ε := min_le_left _ _
  have hr1 : r ≤ 1 := min_le_right _ _
  by_contra hnone
  have hsub : C ∩ Ioo (x-r) (x+r) ⊆ {x} := by
    intro y hy
    have hyU : y ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      exact (abs_lt.mpr ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩).trans_le hrε)
    have heq : y = x := by
      by_contra hne
      exact hnone ⟨y, ⟨hyU, hy.1⟩, hne⟩
    exact heq
  have hzero : volume (C ∩ Ioo (x-r) (x+r)) = 0 := by
    exact le_antisymm (by simpa using measure_mono (μ := volume) hsub) zero_le
  have hpos : 0 < ENNReal.ofReal (κ*r) := ENNReal.ofReal_pos.mpr (mul_pos hκ hr)
  have := hden x hx r hr hr1
  rw [hzero] at this
  exact (not_lt_of_ge this) hpos

/-- The final geometric assembly, conditional on the actual constructed sets.
This proves all claimed properties of C from those explicit set hypotheses.
It proves neither the existence of D and B nor the operator-theoretic claims. -/
theorem geometric_assembly {D B : Set ℝ} {γ : ℝ}
    (hDcompact : IsCompact D) (hDnonneg : D ⊆ Ici 0) (hD0 : 0 ∈ D)
    (hBcompact : IsCompact B) (hBsub : B ⊆ Icc 0 1)
    (hB0 : 0 ∈ B) (hB1 : 1 ∈ B)
    (hND : IsNowhereDense (D+B))
    (hmeasure : ENNReal.ofReal (1-γ) < volume B)
    (hden : ∀ b ∈ B, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal ((7/16 : ℝ)*r) ≤ volume (B ∩ Ioo (b-r) (b+r))) :
    ∃ C : Set ℝ, C = (D+B) ∩ Icc 0 1 ∧
      C.Nonempty ∧ IsCompact C ∧ Perfect C ∧ IsNowhereDense C ∧
      C ⊆ Icc 0 1 ∧ 0 ∈ C ∧ 1 ∈ C ∧
      ENNReal.ofReal (1-γ) < volume C ∧
      (∀ c ∈ C, ∀ r : ℝ, 0 < r → r ≤ 1 →
        ENNReal.ofReal ((7/32 : ℝ)*r) ≤ volume (C ∩ Ioo (c-r) (c+r))) := by
  let C := (D+B) ∩ Icc (0 : ℝ) 1
  have hbase : B ⊆ C := base_subset_clipped_sum hD0 hBsub
  have htop := clipped_sum_topology hDcompact hBcompact hND
  have hdensity : ∀ c ∈ C, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal ((7/32 : ℝ)*r) ≤ volume (C ∩ Ioo (c-r) (c+r)) := by
    intro c hc r hr hr1
    convert clipped_sum_density hDnonneg hD0 hBsub hB1 hden c hc r hr hr1 using 1
    norm_num
  have hperfect : Perfect C :=
    perfect_of_local_density htop.1.isClosed (by norm_num : (0:ℝ) < 7/32) hdensity
  exact ⟨C, rfl, ⟨0, hbase hB0⟩, htop.1, hperfect, htop.2,
    inter_subset_right, hbase hB0, hbase hB1,
    hmeasure.trans_le (measure_mono hbase), hdensity⟩

/-- Adjoining [1,∞) extends the local density estimate to every finite positive
radius, as required for the inverse-spectral input. -/
theorem halfLine_extension_density {B : Set ℝ} {κ : ℝ}
    (hB : B ⊆ Icc 0 1) (hB0 : 0 ∈ B) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hden : ∀ b ∈ B, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (κ*r) ≤ volume (B ∩ Ioo (b-r) (b+r))) :
    ∀ x ∈ B ∪ Ici 1, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (κ*r) ≤ volume ((B ∪ Ici 1) ∩ Ioo (x-r) (x+r)) := by
  have hmass : ENNReal.ofReal κ ≤ volume B := by
    have h := (hden 0 hB0 1 (by norm_num) le_rfl).trans
      (measure_mono inter_subset_left)
    simpa using h
  intro x hx r hr
  rcases hx with hx | hx
  · by_cases hr1 : r ≤ 1
    · exact (hden x hx r hr hr1).trans (measure_mono (by
        intro y hy
        exact ⟨Or.inl hy.1, hy.2⟩))
    · have hrbig : 1 < r := lt_of_not_ge hr1
      have hx0 := (hB hx).1
      have hx1 := (hB hx).2
      have hdisj : Disjoint B (Ioo 1 (x+r)) := by
        rw [disjoint_left]
        intro y hy hyI
        linarith [(hB hy).2, hyI.1]
      have hsub : B ∪ Ioo 1 (x+r) ⊆ (B ∪ Ici 1) ∩ Ioo (x-r) (x+r) := by
        intro y hy
        rcases hy with hy | hy
        · have hy0 := (hB hy).1
          have hy1 := (hB hy).2
          exact ⟨Or.inl hy, ⟨by linarith, by linarith⟩⟩
        · exact ⟨Or.inr hy.1.le, ⟨by linarith [hy.1], hy.2⟩⟩
      have hunion := measure_mono (μ := volume) hsub
      rw [measure_union hdisj measurableSet_Ioo, Real.volume_Ioo] at hunion
      calc
        ENNReal.ofReal (κ*r) ≤ ENNReal.ofReal (κ+(x+r-1)) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith [mul_nonneg (sub_nonneg.mpr hκ1) (sub_nonneg.mpr hrbig.le)]
        _ = ENNReal.ofReal κ + ENNReal.ofReal (x+r-1) :=
          ENNReal.ofReal_add hκ (by linarith)
        _ ≤ volume B + ENNReal.ofReal (x+r-1) := add_le_add hmass le_rfl
        _ ≤ _ := hunion
  · have hsub : Ioo x (x+r) ⊆ (B ∪ Ici 1) ∩ Ioo (x-r) (x+r) := by
      intro y hy
      have hx1 : 1 ≤ x := hx
      exact ⟨Or.inr (hx1.trans hy.1.le), ⟨by linarith [hy.1], hy.2⟩⟩
    calc
      ENNReal.ofReal (κ*r) ≤ ENNReal.ofReal r :=
        ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = volume (Ioo x (x+r)) := by rw [Real.volume_Ioo]; congr 1; ring
      _ ≤ _ := measure_mono hsub

#print axioms halfLine_sum_identity
#print axioms base_subset_clipped_sum
#print axioms clipped_sum_topology
#print axioms clipped_sum_density
#print axioms perfect_of_local_density
#print axioms geometric_assembly
#print axioms halfLine_extension_density

end Cantor
