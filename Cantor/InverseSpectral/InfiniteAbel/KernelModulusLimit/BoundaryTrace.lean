module

public import Cantor.InverseSpectral.InfiniteAbel.KernelModulusLimit.GlobalMajorant
public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.HarmonicSquareTrace

/-! # Genuine finite upper non-tangential traces of the actual source branch

The compact branch is the literal source product after reciprocal change
of coordinates. Its actual global modulus majorant restricts to the
upper half-plane, where harmonic-square Fatou supplies finite traces.
No boundary value or Hardy-membership premise is introduced.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open UpperHalfPlane (upperHalfPlaneSet)
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy Cantor.InverseSpectral.DirectCauchy.CauchyTransform
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

def sourceCompactBranch (theta : Divisors ℕ) (w : ℂ) : ℂ :=
  d.sourceKernelBranch hE hmin hU theta (kelvinCoordinate w)

theorem kelvinCoordinate_not_mem_ray_of_upper {w : ℂ} (hw : w∈upperHalfPlaneSet) :
    kelvinCoordinate w∉realRay 0 := by
  have hw0 : w≠0 := by intro heq;change 0<w.im at hw;rw [heq,zero_im] at hw;exact lt_irrefl _ hw
  have hn : 0<Complex.normSq w := Complex.normSq_pos.mpr hw0
  have him : (kelvinCoordinate w).im<0 := by
    simp only [kelvinCoordinate,sub_im,one_im,sub_zero,inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hw) hn
  exact fun h=>(ne_of_lt him) h.1

theorem differentiableOn_sourceCompactBranch
    (hgap : Summable (fun g : ComplementaryGap E=>g.width)) (theta : Divisors ℕ) :
    DifferentiableOn ℂ (d.sourceCompactBranch hE hmin hU theta) upperHalfPlaneSet := by
  intro w hw
  have hw0 : w≠0 := by intro heq;change 0<w.im at hw;rw [heq,zero_im] at hw;exact lt_irrefl _ hw
  have hT : AnalyticAt ℂ kelvinCoordinate w := (analyticAt_id.inv hw0).sub analyticAt_const
  exact ((d.analyticOnNhd_sourceKernelBranch hE hmin hU hgap theta
    (kelvinCoordinate w) (kelvinCoordinate_not_mem_ray_of_upper hw)).comp hT).differentiableAt.differentiableWithinAt

theorem exists_actual_sourceCompactBranch_nontangential_trace
    (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) (theta : Divisors ℕ) :
    ∃f : ℝ→ℂ,AEStronglyMeasurable f volume ∧
      ∀ᵐx : ℝ,∀alpha : ℝ,Tendsto (d.sourceCompactBranch hE hmin hU theta)
        (nontangentialFilter alpha x) (𝓝 (f x)) := by
  obtain ⟨V,hVH,hV0,hVmaj⟩ := d.exists_actual_global_source_modulus_majorant hE hmin hU hgap hmu theta
  have hsub : upperHalfPlaneSet⊆(realCarrier (compactSpectrum E))ᶜ := by
    intro w hw hc
    exact (ne_of_gt hw) hc.1
  apply exists_finite_nontangential_trace_of_harmonic_square_majorant
    (d.differentiableOn_sourceCompactBranch hE hmin hU hgap theta)
    (hVH.mono hsub) (fun w hw=>hV0 w (hsub hw))
  intro w hw
  change ‖d.sourceKernelBranch hE hmin hU theta (kelvinCoordinate w)‖^2≤V w
  rw [←d.sourceSquareLimit_eq_slit hE hmin hU theta (kelvinCoordinate_not_mem_ray_of_upper hw)]
  exact hVmaj w (hsub hw)

#print axioms kelvinCoordinate_not_mem_ray_of_upper
#print axioms differentiableOn_sourceCompactBranch
#print axioms exists_actual_sourceCompactBranch_nontangential_trace

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
