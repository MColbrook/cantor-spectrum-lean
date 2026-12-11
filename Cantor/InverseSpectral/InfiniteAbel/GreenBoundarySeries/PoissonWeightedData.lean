module

public import Cantor.InverseSpectral.InfiniteAbel.GreenBoundarySeries.BoundaryIntegrability
public import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # Exact weighted Poisson boundary integrability and mass

The canonical Poisson measure is dx/(1+x²). Its exact density is pi
times the Poisson kernel at i. This converts the actual absolute
integrability already proved, without an extra boundary assumption.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open scoped Topology ENNReal

theorem weighted_poisson_data_of_integrable_at_I {f : ℝ→ℝ}
    (hi : Integrable (fun x : ℝ=>upperHalfPlanePoissonKernel I x*f x) volume) :
    Integrable f upperHalfPlanePoissonMeasure ∧
      (∫x : ℝ,f x∂upperHalfPlanePoissonMeasure)=Real.pi*(∫x : ℝ,upperHalfPlanePoissonKernel I x*f x) := by
  have heq : (fun x : ℝ=>(1+x^2)⁻¹ • f x)=
      (fun x : ℝ=>Real.pi*(upperHalfPlanePoissonKernel I x*f x)) := by
    funext x
    simp only [smul_eq_mul,upperHalfPlanePoissonKernel_I]
    field_simp [Real.pi_ne_zero,show (1+x^2)≠0 by positivity]
  have hwi : Integrable f upperHalfPlanePoissonMeasure :=
    integrable_upperHalfPlanePoissonMeasure_iff_integrable_smul.mpr (by rw [heq];exact hi.const_mul Real.pi)
  refine ⟨hwi,?_⟩
  rw [upperHalfPlanePoissonMeasure_eq_withDensity,
    TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop)
      (Eventually.of_forall (fun x : ℝ=>by positivity)),heq,integral_const_mul]

#print axioms weighted_poisson_data_of_integrable_at_I

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

include hE hmin hU

theorem originalGreen_weighted_boundary_data (p : ℝ) :
    Integrable (fun x : ℝ=>originalDenjoyGreen d.original p (x : ℂ)) upperHalfPlanePoissonMeasure ∧
      (∫x : ℝ,originalDenjoyGreen d.original p (x : ℂ)∂upperHalfPlanePoissonMeasure)=
        Real.pi*originalDenjoyGreen d.original p I := by
  by_cases hp : p∈E
  · simp only [originalDenjoyGreen_zero_of_pole_mem d.enumeration d.original d.labels
      d.original_left d.original_right hmin hp,integrable_zero,integral_zero,mul_zero,and_self]
    exact ⟨integrable_const 0,trivial⟩
  · have hpΩ : (p : ℂ)∈(realCarrier E)ᶜ := fun h=>hp h.2
    have hden0 : ENNReal.ofReal d.densityConstant≤volume (E∩Ioo (-1) 1) := by
      simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 (by norm_num)
    have hreg := continuous_originalGreenRegularPart d.enumeration d.original d.labels
      d.original_left d.original_right hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density hpΩ
    obtain ⟨R,M,hR,hM,hext⟩ := exists_exterior_originalGreen_bound d.enumeration d.original d.labels
      d.original_left d.original_right hE hmin d.densityConstant_pos hden0 p
    have hi := integrable_boundary_poisson_of_logarithmic_regular_part hreg (fun w hwp=>by
      rw [originalGreenRegularPart_of_ne d.original p hwp];ring)
      (originalDenjoyGreen_nonneg d.enumeration d.original d.labels d.original_left d.original_right
        hE hmin d.densityConstant_pos hden0 p) hext (show I∈UpperHalfPlane.upperHalfPlaneSet by change 0<(I : ℂ).im;norm_num)
    obtain ⟨hwi,heq⟩ := weighted_poisson_data_of_integrable_at_I hi
    refine ⟨hwi,?_⟩
    rw [heq,←d.originalGreen_eq_boundary_poisson hE hmin hU p (show I∈UpperHalfPlane.upperHalfPlaneSet by change 0<(I : ℂ).im;norm_num)]

#print axioms originalGreen_weighted_boundary_data

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
