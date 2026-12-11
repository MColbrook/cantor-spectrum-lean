module

public import Cantor.InverseSpectral.InfiniteAbel.EvaluationSource.Basic
public import Cantor.InverseSpectral.DirectCauchy.CauchyMajorant.CauchyInfinity

/-! # Full planar normalization of the actual evaluation source

The reciprocal coordinate tends to -1 along the whole complex
cobounded filter. The correctly normalized source bracket tends to
zero, while the actual supported Cauchy mass has its full planar limit.
No nonreal, angular, or glued-extension normalization is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter MeasureTheory Set TauCeti
open Cantor.Operators
open scoped Topology

theorem evaluationSourceDomain_mem_cobounded : evaluationSourceDomain∈cobounded ℂ := by
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (2:ℝ)] with w hw
  have hw0 : w≠0 := norm_pos_iff.mp (by linarith : 0<‖w‖)
  have hnorm := inv_anti₀ (by norm_num : (0:ℝ)<2) hw.le
  norm_num at hnorm
  have hre := Complex.re_le_norm w⁻¹
  rw [norm_inv] at hre
  have hT : (kelvinCoordinate w).re<0 := by
    simp only [kelvinCoordinate,sub_re,one_re]
    linarith
  exact ⟨hw0,fun h => (not_le_of_gt hT) h.2⟩

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Bornology Complex Filter MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization.Boundary
open Cantor.InverseSpectral.InfiniteAbel Cantor.InverseSpectral.DirectCauchy
open scoped Topology

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem tendsto_evaluation_source_bracket_cobounded
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) (theta psi : Divisors ℕ) :
    Tendsto (fun w : ℂ => d.sourceKernelBranch hE hmin hU psi (kelvinCoordinate w)/
      (d.sourceKernelBranch hE hmin hU theta (kelvinCoordinate w)*d.sourceKernelBranch hE hmin hU psi (-1))-
      (d.sourceKernelBranch hE hmin hU theta (-1))⁻¹) (cobounded ℂ) (𝓝 0) := by
  have hneg : (-1:ℂ)∉realRay 0 := by rintro ⟨_,h⟩;norm_num at h
  have hT : Tendsto kelvinCoordinate (cobounded ℂ) (𝓝 (-1)) := by
    change Tendsto (fun w : ℂ => w⁻¹-1) (cobounded ℂ) (𝓝 (-1))
    simpa only [zero_sub] using
      (tendsto_inv₀_cobounded : Tendsto (fun w : ℂ => w⁻¹) (cobounded ℂ) (𝓝 0)).sub_const 1
  have ht := (d.analyticOnNhd_sourceKernelBranch hE hmin hU hgap theta (-1) hneg).continuousAt.tendsto.comp hT
  have hp := (d.analyticOnNhd_sourceKernelBranch hE hmin hU hgap psi (-1) hneg).continuousAt.tendsto.comp hT
  have hb := (hp.div (ht.mul_const (d.sourceKernelBranch hE hmin hU psi (-1)))
    (mul_ne_zero (d.sourceKernelBranch_ne_zero hE hmin hU theta (-1))
      (d.sourceKernelBranch_ne_zero hE hmin hU psi (-1)))).sub_const
        (d.sourceKernelBranch hE hmin hU theta (-1))⁻¹
  have hz : d.sourceKernelBranch hE hmin hU psi (-1)/
      (d.sourceKernelBranch hE hmin hU theta (-1)*d.sourceKernelBranch hE hmin hU psi (-1))-
      (d.sourceKernelBranch hE hmin hU theta (-1))⁻¹=0 := by
    field_simp [d.sourceKernelBranch_ne_zero hE hmin hU theta (-1),
      d.sourceKernelBranch_ne_zero hE hmin hU psi (-1)]
    <;> ring
  simpa only [hz,Function.comp_def,Pi.div_apply,Pi.mul_apply] using! hb

theorem tendsto_mul_evaluationSource_cobounded
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) (theta psi : Divisors ℕ)
    (nu : Measure ℝ) [IsFiniteMeasure nu] (hs : nu (compactSpectrum E)ᶜ=0) :
    Tendsto (fun w : ℂ => w*d.evaluationSource hE hmin hU theta psi nu w) (cobounded ℂ) (𝓝 0) := by
  have hCT := tendsto_mul_cauchy_transform_cobounded (compactSpectrum_subset_unit_interval hmin) nu (ae_iff.mpr hs)
  have hp := (d.tendsto_evaluation_source_bracket_cobounded hE hmin hU hgap theta psi).mul hCT
  have hp' : Tendsto (fun w : ℂ =>
      (d.sourceKernelBranch hE hmin hU psi (kelvinCoordinate w)/
        (d.sourceKernelBranch hE hmin hU theta (kelvinCoordinate w)*d.sourceKernelBranch hE hmin hU psi (-1))-
        (d.sourceKernelBranch hE hmin hU theta (-1))⁻¹)*(w*resolventTransform nu w))
        (cobounded ℂ) (𝓝 0) := by simpa only [zero_mul] using hp
  apply hp'.congr'
  exact Eventually.of_forall (fun w => by unfold evaluationSource;ring)

theorem tendsto_mul_of_eqOn_evaluationSource
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) (theta psi : Divisors ℕ)
    (nu : Measure ℝ) [IsFiniteMeasure nu] (hs : nu (compactSpectrum E)ᶜ=0)
    {F : ℂ→ℂ} (hF : EqOn F (d.evaluationSource hE hmin hU theta psi nu) evaluationSourceDomain) :
    Tendsto (fun w : ℂ => w*F w) (cobounded ℂ) (𝓝 0) := by
  apply (d.tendsto_mul_evaluationSource_cobounded hE hmin hU hgap theta psi nu hs).congr'
  filter_upwards [evaluationSourceDomain_mem_cobounded] with w hw
  rw [hF hw]

#print axioms Cantor.InverseSpectral.InfiniteAbel.evaluationSourceDomain_mem_cobounded
#print axioms tendsto_evaluation_source_bracket_cobounded
#print axioms tendsto_mul_evaluationSource_cobounded
#print axioms tendsto_mul_of_eqOn_evaluationSource

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
