module

public import Cantor.InverseSpectral.InfiniteAbel.GreenBoundarySeries.PointControl
public import Cantor.InverseSpectral.InfiniteAbel.GreenBoundarySeries.IntegrableSeries
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Function

/-! # The actual summable Green boundary datum and Poisson series identity

Summability at physical -1 gives actual weighted L1 summability at i.
Tonelli constructs the literal boundary series. At every upper point,
the actual norm-integral budget justifies interchanging series and
integral. Every summand is exactly zero on the original spectral set.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open UpperHalfPlane (upperHalfPlaneSet)
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

def greenBoundarySeries (p : ℕ→ℝ) (x : ℝ) : ℝ :=
  ∑'j,originalDenjoyGreen d.original (p j) (x : ℂ)

include hE hmin hU

theorem greenBoundarySeries_integrable_and_zero (p : ℕ→ℝ) (hp : ∀j,0≤p j)
    (hs : Summable (fun j=>originalDenjoyGreen d.original (p j) (-1))) :
    Integrable (d.greenBoundarySeries p) upperHalfPlanePoissonMeasure ∧
      ∀x∈E,d.greenBoundarySeries p x=0 := by
  have hden0 : ENNReal.ofReal d.densityConstant≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 (by norm_num)
  have hG0 (j : ℕ) (x : ℝ) := originalDenjoyGreen_nonneg d.enumeration d.original d.labels
    d.original_left d.original_right hE hmin d.densityConstant_pos hden0 (p j) (x : ℂ)
  have hwi (j : ℕ) := (d.originalGreen_weighted_boundary_data hE hmin hU (p j)).1
  have hnorm : Summable (fun j=>∫x : ℝ,‖originalDenjoyGreen d.original (p j) (x : ℂ)‖∂upperHalfPlanePoissonMeasure) := by
    have hIcut : I∉realRay 0 := fun h=>by have hi : (I : ℂ).im=0 := h.1;norm_num at hi
    apply ((d.summable_originalGreen_at_point hE hmin hU p hp hs hIcut).mul_left Real.pi).congr
    intro j
    rw [show (∫x : ℝ,‖originalDenjoyGreen d.original (p j) (x : ℂ)‖∂upperHalfPlanePoissonMeasure)=
      ∫x : ℝ,originalDenjoyGreen d.original (p j) (x : ℂ)∂upperHalfPlanePoissonMeasure from
      integral_congr_ae (Eventually.of_forall (fun x=>Real.norm_of_nonneg (hG0 j x))),
      (d.originalGreen_weighted_boundary_data hE hmin hU (p j)).2]
  refine ⟨(integrable_series_of_summable_norm_integrals hwi hnorm).1,?_⟩
  intro x hx
  change (∑'j,originalDenjoyGreen d.original (p j) (x : ℂ))=0
  simp only [originalDenjoyGreen_zero_on_original d.enumeration d.original d.labels
    d.original_left d.original_right hmin _ (show (x : ℂ)∈realCarrier E from ⟨by simp,hx⟩),tsum_zero]

theorem originalGreen_series_eq_poisson (p : ℕ→ℝ) (hp : ∀j,0≤p j)
    (hs : Summable (fun j=>originalDenjoyGreen d.original (p j) (-1)))
    {z : ℂ} (hz : z∈upperHalfPlaneSet) :
    (∑'j,originalDenjoyGreen d.original (p j) z)=
      (upperHalfPlanePoissonIntegralFun (fun x=>(d.greenBoundarySeries p x : ℂ)) z).re := by
  have hden0 : ENNReal.ofReal d.densityConstant≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 (by norm_num)
  have hwi (j : ℕ) := (d.originalGreen_weighted_boundary_data hE hmin hU (p j)).1
  have hi (j : ℕ) : Integrable (fun x : ℝ=>upperHalfPlanePoissonKernel z x*
      originalDenjoyGreen d.original (p j) (x : ℂ)) volume := by
    simpa only [smul_eq_mul] using integrable_upperHalfPlanePoissonKernel_smul (hwi j) z
  have hnorm : Summable (fun j=>∫x : ℝ,‖upperHalfPlanePoissonKernel z x*
      originalDenjoyGreen d.original (p j) (x : ℂ)‖) := by
    apply (d.summable_originalGreen_at_point hE hmin hU p hp hs (fun h=>(ne_of_gt hz) h.1)).congr
    intro j
    rw [d.originalGreen_eq_boundary_poisson hE hmin hU (p j) hz]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x=>(Real.norm_of_nonneg (mul_nonneg
      (upperHalfPlanePoissonKernel_nonneg hz.le x) (originalDenjoyGreen_nonneg d.enumeration d.original d.labels
        d.original_left d.original_right hE hmin d.densityConstant_pos hden0 _ _))).symm)
  have hsum := integral_tsum_of_summable_integral_norm hi hnorm
  have hg := (d.greenBoundarySeries_integrable_and_zero hE hmin hU p hp hs).1
  have hgC : Integrable (fun x=>(d.greenBoundarySeries p x : ℂ)) upperHalfPlanePoissonMeasure := hg.ofReal
  have hRe := re_upperHalfPlanePoissonIntegralFun hgC z
  calc
    _=∑'j,∫x : ℝ,upperHalfPlanePoissonKernel z x*originalDenjoyGreen d.original (p j) (x : ℂ) :=
      tsum_congr (fun j=>d.originalGreen_eq_boundary_poisson hE hmin hU (p j) hz)
    _=∫x : ℝ,∑'j,upperHalfPlanePoissonKernel z x*originalDenjoyGreen d.original (p j) (x : ℂ) := hsum
    _=∫x : ℝ,upperHalfPlanePoissonKernel z x*d.greenBoundarySeries p x := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x=>by dsimp only [greenBoundarySeries];rw [tsum_mul_left])
    _=_ := by simpa only [ofReal_re] using hRe.symm

#print axioms greenBoundarySeries_integrable_and_zero
#print axioms originalGreen_series_eq_poisson

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
