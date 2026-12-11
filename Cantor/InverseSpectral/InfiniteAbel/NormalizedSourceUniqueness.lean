module

public import Cantor.InverseSpectral.InfiniteAbel.EvaluationNonrealMajorant
public import Cantor.InverseSpectral.InfiniteAbel.SourceKernelConjugation
public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.SquareMajorantUniqueness
public import Mathlib.Analysis.Analytic.Uniqueness

/-! # Actual normalized source uniqueness from its zero boundary trace

The actual global numerator-square majorant supplies the upper Hardy
uniqueness input. Genuine positive compact carrier measure then forces
the numerator to vanish on the upper compact half-plane. Reciprocal
coordinates and the analytic identity theorem extend this to the whole
physical slit plane. Positive proportionality of source norms follows
by exact normalization algebra, without a global multivalued branch.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti UpperHalfPlane
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy Cantor.InverseSpectral.DirectCauchy.CauchyTransform
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem evaluationNumerator_zero_of_upper_zero_trace
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E=>g.width)) (theta psi : Divisors ℕ)
    (htrace : ∀ᵐt∂volume.restrict (compactSpectrum E),
      HasUpperNontangentialTrace
        (fun w=>d.evaluationNumerator hE hmin hU theta psi (kelvinCoordinate w)) t 0) :
    EqOn (d.evaluationNumerator hE hmin hU theta psi) 0 (realRay 0)ᶜ := by
  obtain ⟨H,hH,hH0,hBound⟩ := d.exists_actual_evaluation_numerator_square_majorant hE hmin hU hgap hmu theta psi
  have hUpper : DifferentiableOn ℂ (fun w=>d.evaluationNumerator hE hmin hU theta psi (kelvinCoordinate w))
      upperHalfPlaneSet := by
    convert! (((d.differentiableOn_sourceCompactBranch hE hmin hU hgap psi).div_const
      (d.sourceKernelBranch hE hmin hU psi (-1))).sub
        ((d.differentiableOn_sourceCompactBranch hE hmin hU hgap theta).div_const
          (d.sourceKernelBranch hE hmin hU theta (-1)))) using 1
  have hsub : upperHalfPlaneSet⊆(realCarrier (compactSpectrum E))ᶜ := fun z hz h=>(ne_of_gt hz) h.1
  have hVertical : ∀ᵐ(t : ℝ)∂volume.restrict (compactSpectrum E),
      Tendsto (fun y : ℝ=>d.evaluationNumerator hE hmin hU theta psi
        (kelvinCoordinate ((t : ℂ)+(y : ℂ)*I))) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [htrace] with t ht
    exact (ht 1 zero_lt_one).comp (upper_vertical_tendsto_cone t zero_lt_one)
  have hZeroUpper := eq_zero_upper_of_square_majorant_zero_vertical_trace
    (compactSpectrum_measure_pos hE hmin d.densityConstant_pos d.densityConstant_le_one d.density)
    hUpper (hH.mono hsub) (fun z hz=>hH0 z (hsub hz))
    (fun z hz=>hBound z (ne_of_gt hz)) hVertical
  have hLower : ∀z : ℂ,z.im<0 → d.evaluationNumerator hE hmin hU theta psi z=0 := by
    intro z hz
    have hne : z+1≠0 := by intro h;have hi:=congrArg Complex.im h;simp only [add_im,one_im,add_zero,zero_im] at hi;linarith
    have hup : 0<((z+1)⁻¹).im := by
      rw [inv_im]
      have him : (z+1).im=z.im := by simp only [add_im,one_im,add_zero]
      rw [him]
      exact div_pos (neg_pos.mpr hz) (Complex.normSq_pos.mpr hne)
    have h := hZeroUpper ((z+1)⁻¹) hup
    have hT : kelvinCoordinate ((z+1)⁻¹)=z := by simp only [kelvinCoordinate,inv_inv,add_sub_cancel_right]
    rw [hT] at h
    exact h
  have hRaw : AnalyticOnNhd ℂ (d.evaluationNumerator hE hmin hU theta psi) (realRay 0)ᶜ := by
    exact ((d.analyticOnNhd_sourceKernelBranch hE hmin hU hgap psi).div_const).sub
      ((d.analyticOnNhd_sourceKernelBranch hE hmin hU hgap theta).div_const)
  have hbase : (-I : ℂ)∉realRay 0 := by intro h;have hi:=h.1;norm_num at hi
  have hnear : d.evaluationNumerator hE hmin hU theta psi=ᶠ[𝓝 (-I : ℂ)] 0 := by
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by norm_num : (-I : ℂ).im<0)] with z hz
    exact hLower z hz
  exact hRaw.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_slit_plane hbase hnear

theorem proportional_source_norms_of_zero_evaluationNumerator (theta psi : Divisors ℕ)
    (hzero : EqOn (d.evaluationNumerator hE hmin hU theta psi) 0 (realRay 0)ᶜ) :
    ∃A : ℝ,0<A ∧ ∀z : ℂ,z∉realRay 0 →
      ‖d.sourceKernelBranch hE hmin hU theta z‖^2=A*‖d.sourceKernelBranch hE hmin hU psi z‖^2 := by
  let c : ℂ := d.sourceKernelBranch hE hmin hU theta (-1)/d.sourceKernelBranch hE hmin hU psi (-1)
  have hc : c≠0 := div_ne_zero (d.sourceKernelBranch_ne_zero hE hmin hU theta (-1))
    (d.sourceKernelBranch_ne_zero hE hmin hU psi (-1))
  refine ⟨‖c‖^2,sq_pos_of_pos (norm_pos_iff.mpr hc),?_⟩
  intro z hz
  have h := hzero hz
  change d.sourceKernelBranch hE hmin hU psi z/d.sourceKernelBranch hE hmin hU psi (-1)-
    d.sourceKernelBranch hE hmin hU theta z/d.sourceKernelBranch hE hmin hU theta (-1)=0 at h
  have heq : d.sourceKernelBranch hE hmin hU theta z=c*d.sourceKernelBranch hE hmin hU psi z := by
    dsimp only [c]
    field_simp [d.sourceKernelBranch_ne_zero hE hmin hU theta (-1),d.sourceKernelBranch_ne_zero hE hmin hU psi (-1)] at h ⊢
    linear_combination -h
  rw [heq,norm_mul,mul_pow]

#print axioms evaluationNumerator_zero_of_upper_zero_trace
#print axioms proportional_source_norms_of_zero_evaluationNumerator

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
