module

public import Cantor.InverseSpectral.InfiniteAbel.MartinCoordinateComparison
public import Cantor.InverseSpectral.InfiniteAbel.MartinLowerBound
public import Cantor.InverseSpectral.InfiniteAbel.CoordinateConvergence

/-! # A genuine common Martin majorant for the actual finite prefix coordinates

An actual positive Martin witness inside the selected original gap
constructs the vertical separator and its positive lower bound. Original
homogeneity supplies the positive-Lebesgue piece for comparison. Thus the
same constant controls every finite prefix coordinate; no finite-prefix
homogeneity or unproved boundary/infinity estimate is supplied.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.Operators Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  {G : ℝ} (hG : ∀ n, (∑ j : Fin n, ((D n).right j - (D n).left j)) ≤ G)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ c ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa * r) ≤ volume (E ∩ Ioo (c-r) (c+r)))

include ha hb hG hE hmin hU hk hk1 hden

theorem exists_uniform_prefix_martin_separator (k : ℕ) :
    ∃ c ∈ Ioo (enum k).left (enum k).right, ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ,
        (∀ z : ℂ, z.re < c → prefixHarmonicCoordinate enum D labels k n z ≤ C * infiniteMartin D z) ∧
        (∀ z : ℂ, c < z.re → 1 - prefixHarmonicCoordinate enum D labels k n z ≤ C * infiniteMartin D z) := by
  obtain ⟨c, hc, hpos⟩ := exists_positive_infiniteMartin_in_gap enum D labels ha hb hG k
  have hMc := continuous_infiniteMartin enum D labels ha hb hG hE hmin hU hk hk1 hden
  obtain ⟨m, hm, hline⟩ := exists_positive_vertical_martin_lower hMc
    (freeMartin_le_infiniteMartin D hG) hpos
  let A : Set ℝ := E ∩ Icc (-1) 1
  have hA : MeasurableSet A := hE.measurableSet.inter measurableSet_Icc
  have hbA : IsBounded A :=
    (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).isBounded.subset inter_subset_right
  have hmA : 0 < volume.real A := by
    have hmass := homogeneous_interval_mass hE (c := 0) (r := 1) (by norm_num) hk
      (by simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num))
    exact hk.trans_le (by simpa only [A, mul_one, zero_sub, zero_add] using hmass)
  refine ⟨c, hc, m⁻¹, inv_pos.mpr hm, fun n => ?_⟩
  apply subharmonic_coordinate_martin_separator hE hA hbA hmA inter_subset_left
    (continuous_prefixHarmonicCoordinate enum D labels k n) hMc
    (harmonicOnNhd_infiniteMartin enum D labels ha hb hG hE hmin hU)
    (prefixHarmonicCoordinate_mem_Icc enum D labels k n) (infiniteMartin_nonneg D hG)
    hc.1 hc.2 (inv_nonneg.mpr hm.le)
  · simpa only [prefixHarmonicCoordinate, hb] using
      (D (n+k+1)).subharmonicOn_normalizedHarmonicCoordinate_left
        (labels (n+k+1) ⟨k, by omega⟩)
  · simpa only [prefixHarmonicCoordinate, ha] using
      (D (n+k+1)).subharmonicOn_normalizedHarmonicCoordinate_complement_right
        (labels (n+k+1) ⟨k, by omega⟩)
  · exact disjoint_left.mpr (fun x hx hxgap => (enum k).not_mem hxgap hx)
  · exact fun z hz => prefixHarmonicCoordinate_boundary_value enum D labels ha hb hmin k n hz
  · intro z hz
    rw [← div_eq_inv_mul]
    exact (one_le_div hm).mpr (hline z hz)

theorem exists_infinite_coordinate_martin_separator (k : ℕ) :
    ∃ c ∈ Ioo (enum k).left (enum k).right, ∃ C : ℝ, 0 < C ∧
      (∀ z : ℂ, z.re < c →
        infiniteHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden k z ≤ C * infiniteMartin D z) ∧
      (∀ z : ℂ, c < z.re →
        1 - infiniteHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden k z ≤ C * infiniteMartin D z) := by
  obtain ⟨c, hc, C, hC, hbound⟩ := exists_uniform_prefix_martin_separator enum D labels ha hb hG
    hE hmin hU hk hk1 hden k
  refine ⟨c, hc, C, hC, ?_, ?_⟩
  · intro z hz
    exact le_of_tendsto (tendsto_prefixHarmonicCoordinate_pointwise hE hmin hU enum D labels ha hb
      hk hk1 hden k z) (Eventually.of_forall (fun n => (hbound n).1 z hz))
  · intro z hz
    have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub (tendsto_prefixHarmonicCoordinate_pointwise
      hE hmin hU enum D labels ha hb hk hk1 hden k z)
    exact le_of_tendsto ht (Eventually.of_forall (fun n => (hbound n).2 z hz))

#print axioms exists_uniform_prefix_martin_separator
#print axioms exists_infinite_coordinate_martin_separator

end Cantor.InverseSpectral.InfiniteAbel
