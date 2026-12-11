module

public import Cantor.InverseSpectral.InfiniteAbel.GreenBoundarySeries.UpperTrace
public import Cantor.InverseSpectral.InfiniteAbel.NegativeBaseDivisorBudget

/-! # The actual original gap geometry discharges the Green-series budget

Every choice of one pole in each closed original gap is controlled by
the actual summable Martin critical heights. Endpoints are included.
Thus the non-tangential zero theorem applies without a supplied Green
summability premise or any condition on divisor angles.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

include hE hmin hU

theorem summable_originalGreen_closed_gap_poles (p : ℕ→ℝ)
    (hp : ∀j,p j∈Icc (d.enumeration j).left (d.enumeration j).right) :
    Summable (fun j=>originalDenjoyGreen d.original (p j) (-1)) := by
  have hden0 : ENNReal.ofReal d.densityConstant≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 (by norm_num)
  have hM := (summable_actual_limiting_slit_heights d.enumeration d.original d.labels
    d.original_left d.original_right hE hmin hU d.densityConstant_pos d.densityConstant_le_one
    d.density d.original_budget d.original_subsequence_strictMono d.critical_convergence).1
  apply (hM.mul_left 4).of_norm_bounded
  intro j
  rw [Real.norm_of_nonneg (originalDenjoyGreen_nonneg d.enumeration d.original d.labels
    d.original_left d.original_right hE hmin d.densityConstant_pos hden0 _ _)]
  exact negative_base_green_divisor_gap_bound d.enumeration d.original d.labels
    d.original_left d.original_right hE hmin hU d.densityConstant_pos d.densityConstant_le_one
    d.density d.original_budget d.original_subsequence_strictMono d.critical_convergence j (hp j)

theorem originalGreen_closed_gap_series_upper_zero (p : ℕ→ℝ)
    (hp : ∀j,p j∈Icc (d.enumeration j).left (d.enumeration j).right) :
    ∀ᵐx : ℝ,x∈E → ∀aperture : ℝ,0<aperture →
      Tendsto (fun z : ℂ=>∑'j,originalDenjoyGreen d.original (p j) z)
        (𝓝[upperNontangentialCone x aperture] (x : ℂ)) (𝓝 (0 : ℝ)) := by
  exact d.originalGreen_series_upper_zero hE hmin hU p
    (fun j=>(hmin.2 (d.enumeration j).left_mem).trans (hp j).1)
    (d.summable_originalGreen_closed_gap_poles hE hmin hU p hp)

#print axioms summable_originalGreen_closed_gap_poles
#print axioms originalGreen_closed_gap_series_upper_zero

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
