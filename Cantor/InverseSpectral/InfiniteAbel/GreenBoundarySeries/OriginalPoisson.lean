module

public import Cantor.InverseSpectral.InfiniteAbel.GreenBoundarySeries.PoissonBoundary
public import Cantor.InverseSpectral.InfiniteAbel.ActualGreenReferenceData

/-! # The actual original Green function is its actual boundary Poisson integral

The logarithmic regular part, exterior bound, continuity and harmonicity
are the already constructed original Green facts. Carrier poles have
identically zero Green function. Thus every real pole, endpoints included,
has this genuine formula without any measure or boundary oracle.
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

include hE hmin hU

theorem originalGreen_eq_boundary_poisson (p : ℝ) {z : ℂ} (hz : z∈upperHalfPlaneSet) :
    originalDenjoyGreen d.original p z=
      ∫x : ℝ,upperHalfPlanePoissonKernel z x*originalDenjoyGreen d.original p (x : ℂ) := by
  by_cases hp : p∈E
  · simp only [originalDenjoyGreen_zero_of_pole_mem d.enumeration d.original d.labels
      d.original_left d.original_right hmin hp,mul_zero,integral_zero]
  · have hpΩ : (p : ℂ)∈(realCarrier E)ᶜ := fun h=>hp h.2
    have hden0 : ENNReal.ofReal d.densityConstant≤volume (E∩Ioo (-1) 1) := by
      simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 (by norm_num)
    have hc := continuousOn_originalDenjoyGreen d.enumeration d.original d.labels
      d.original_left d.original_right hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density hpΩ
    have hh := harmonicOnNhd_originalDenjoyGreen d.enumeration d.original d.labels
      d.original_left d.original_right hE hmin hU d.densityConstant_pos hden0 hpΩ
    have hH : HarmonicOnNhd (originalDenjoyGreen d.original p) upperHalfPlaneSet := by
      apply hh.mono
      intro w hw
      refine ⟨fun h=>(ne_of_gt hw) h.1,?_⟩
      intro heq
      have hi := congrArg Complex.im (mem_singleton_iff.mp heq)
      rw [ofReal_im] at hi
      exact (ne_of_gt hw) hi
    have hnonneg := originalDenjoyGreen_nonneg d.enumeration d.original d.labels
      d.original_left d.original_right hE hmin d.densityConstant_pos hden0 p
    have hreg := continuous_originalGreenRegularPart d.enumeration d.original d.labels
      d.original_left d.original_right hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density hpΩ
    obtain ⟨R,M,hR,hM,hext⟩ := exists_exterior_originalGreen_bound d.enumeration d.original d.labels
      d.original_left d.original_right hE hmin d.densityConstant_pos hden0 p
    apply poisson_eq_of_logarithmic_regular_part hc hH hnonneg hreg (fun w hwp=>?_) hext hz
    rw [originalGreenRegularPart_of_ne d.original p hwp]
    ring

#print axioms originalGreen_eq_boundary_poisson

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
