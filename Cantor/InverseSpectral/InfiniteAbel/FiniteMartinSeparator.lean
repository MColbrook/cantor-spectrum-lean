module

public import Cantor.InverseSpectral.InfiniteAbel.MartinCoordinateComparison
public import Cantor.InverseSpectral.InfiniteAbel.MartinLowerBound
public import Cantor.InverseSpectral.InfiniteAbel.CoordinateBoundaryDecay

/-! # Actual finite coordinate comparison without any homogeneity assumption

A literal unit interval to the right of all actual gaps is contained in
the finite spectrum and supplies the positive boundary mass needed for
the logarithmic comparison. Therefore any actual Martin lower bound on a
vertical line through the chosen gap controls its harmonic coordinate on
both sides. No finite spectral-density assumption occurs.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex MeasureTheory Set TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology BigOperators

theorem finiteBands_contains_unit_interval {N : ℕ} (D : FiniteGapData N) :
    ∃ B : ℝ, Icc B (B+1) ⊆ D.finiteBands := by
  let B : ℝ := (∑ j : Fin N, |D.right j|) + 1
  have hright (j : Fin N) : D.right j < B := by
    have hsum : |D.right j| ≤ ∑ l : Fin N, |D.right l| :=
      Finset.single_le_sum (fun l _ => abs_nonneg (D.right l)) (Finset.mem_univ j)
    dsimp only [B]
    linarith [le_abs_self (D.right j)]
  refine ⟨B, fun x hx => ⟨?_, ?_⟩⟩
  · have hB : 0 ≤ B := by dsimp only [B]; positivity
    exact hB.trans hx.1
  · intro hgap
    obtain ⟨j, hj⟩ := mem_iUnion.mp hgap
    linarith [hright j, hj.2, hx.1]

theorem normalizedHarmonicCoordinate_le_martin_separator {N : ℕ} (D : FiniteGapData N)
    (k : Fin N) {c C : ℝ} (hc : c ∈ Ioo (D.left k) (D.right k)) (hC : 0 ≤ C)
    (hline : ∀ z : ℂ, z.re = c → 1 ≤ C * D.finiteMartin z) :
    (∀ z : ℂ, z.re < c → D.normalizedHarmonicCoordinate k z ≤ C * D.finiteMartin z) ∧
      (∀ z : ℂ, c < z.re → 1 - D.normalizedHarmonicCoordinate k z ≤ C * D.finiteMartin z) := by
  obtain ⟨B, hB⟩ := D.finiteBands_contains_unit_interval
  have hm : 0 < volume.real (Icc B (B+1)) := by
    rw [Real.volume_real_Icc]
    norm_num
  apply subharmonic_coordinate_martin_separator D.isClosed_finiteBands measurableSet_Icc
    (isCompact_Icc : IsCompact (Icc B (B+1))).isBounded hm hB
    (D.continuous_normalizedHarmonicCoordinate k) D.continuous_finiteMartin
    D.harmonicOnNhd_finiteMartin (D.normalizedHarmonicCoordinate_mem_Icc k)
    D.finiteMartin_nonneg hc.1 hc.2 hC
    (D.subharmonicOn_normalizedHarmonicCoordinate_left k)
    (D.subharmonicOn_normalizedHarmonicCoordinate_complement_right k)
  · exact disjoint_left.mpr (fun x hx hxgap => hx.2 (mem_iUnion.mpr ⟨k, hxgap⟩))
  · exact fun z hz => D.normalizedHarmonicCoordinate_spectral_value k hz
  · exact hline

#print axioms finiteBands_contains_unit_interval
#print axioms normalizedHarmonicCoordinate_le_martin_separator

end Cantor.InverseSpectral.Realization.FiniteGapData
