module

public import Cantor.InverseSpectral.InfiniteAbel.GreenBoundarySeries.PoissonWeightedData
public import Cantor.InverseSpectral.InfiniteAbel.NegativeBaseNormBound

/-! # The actual negative-base Green budget controls every slit-plane point

The already proved normalized Green-log estimate bounds its real part.
It therefore transfers summability at physical -1 to every actual point
of the slit plane, in particular the Poisson normalization point i.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

include hE hmin hU

theorem exists_uniform_originalGreen_point_bound {z : ℂ} (hz : z∉realRay 0) :
    ∃C : ℝ,0≤C ∧ ∀p : ℝ,0≤p →
      originalDenjoyGreen d.original p z≤C*originalDenjoyGreen d.original p (-1) := by
  have hden0 : ENNReal.ofReal d.densityConstant≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 (by norm_num)
  obtain ⟨C,hC,hbound⟩ := exists_compact_negativeBaseGreenLog_bound d.enumeration d.original d.labels
    d.original_left d.original_right hE hmin hU d.densityConstant_pos hden0
    (isCompact_singleton : IsCompact ({z} : Set ℂ)) (by intro w hw;exact hw ▸ hz)
  refine ⟨C,hC,?_⟩
  intro p hp
  let L : ℂ→ℂ := negativeBaseGreenLog d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos hden0 p hp
  have hRe : (L z).re= -originalDenjoyGreen d.original p z :=
    (negativeBaseGreenLog_spec d.enumeration d.original d.labels d.original_left d.original_right
      hE hmin hU d.densityConstant_pos hden0 p hp).2.1 z hz
  calc
    _= -(L z).re := by rw [hRe];ring
    _≤‖L z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    _≤C*originalDenjoyGreen d.original p (-1) := hbound p hp z (by simp)

theorem summable_originalGreen_at_point (p : ℕ→ℝ) (hp : ∀j,0≤p j)
    (hs : Summable (fun j=>originalDenjoyGreen d.original (p j) (-1)))
    {z : ℂ} (hz : z∉realRay 0) :
    Summable (fun j=>originalDenjoyGreen d.original (p j) z) := by
  obtain ⟨C,hC,hbound⟩ := d.exists_uniform_originalGreen_point_bound hE hmin hU hz
  have hden0 : ENNReal.ofReal d.densityConstant≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 (by norm_num)
  apply (hs.mul_left C).of_norm_bounded
  intro j
  rw [Real.norm_of_nonneg (originalDenjoyGreen_nonneg d.enumeration d.original d.labels
    d.original_left d.original_right hE hmin d.densityConstant_pos hden0 _ _)]
  exact hbound (p j) (hp j)

#print axioms exists_uniform_originalGreen_point_bound
#print axioms summable_originalGreen_at_point

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
