module

public import Cantor.InverseSpectral.InfiniteAbel.ActualDivisorAbsoluteContinuity
public import Cantor.InverseSpectral.InfiniteAbel.KernelCompactification
public import Cantor.InverseSpectral.InfiniteAbel.SourceKernelBranch

/-! # The literal evaluation source on its actual reciprocal slit domain

Only the actual source-domain analyticity is asserted. No global branch
extension, character cancellation or reproducing identity is assumed.
The measure argument remains explicit so later constructions can reuse
the exact same actual divisor probability witness.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Comb Cantor.InverseSpectral.Realization.Boundary
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology

def evaluationSourceDomain : Set ℂ := {w | w≠0 ∧ kelvinCoordinate w∉realRay 0}

theorem isOpen_evaluationSourceDomain : IsOpen evaluationSourceDomain := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have hT : ContinuousAt kelvinCoordinate w :=
    (((analyticAt_id : AnalyticAt ℂ (fun z : ℂ => z) w).inv hw.1).sub analyticAt_const).continuousAt
  have hne : ({0}:Set ℂ)ᶜ∈𝓝 w := isOpen_compl_singleton.mem_nhds hw.1
  have hfree := hT.tendsto ((isClosed_realRay 0).isOpen_compl.mem_nhds hw.2)
  filter_upwards [hne,hfree] with z hz hzfree
  exact ⟨hz,hzfree⟩

theorem evaluationSourceDomain_subset_resolvent {E : Set ℝ} (hmin : IsLeast E 0) :
    evaluationSourceDomain⊆(realCarrier (compactSpectrum E))ᶜ := by
  intro w hw hcarrier
  have hphysical := (mem_compactCarrier_iff_kelvinCoordinate hw.1).mp hcarrier
  exact hw.2 ⟨hphysical.1,hmin.2 hphysical.2⟩

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

def evaluationNumerator (theta psi : Divisors ℕ) (z : ℂ) : ℂ :=
  d.sourceKernelBranch hE hmin hU psi z/d.sourceKernelBranch hE hmin hU psi (-1)-
    d.sourceKernelBranch hE hmin hU theta z/d.sourceKernelBranch hE hmin hU theta (-1)

def evaluationSource (theta psi : Divisors ℕ) (nu : Measure ℝ) (w : ℂ) : ℂ :=
  (d.sourceKernelBranch hE hmin hU psi (kelvinCoordinate w)/
      (d.sourceKernelBranch hE hmin hU theta (kelvinCoordinate w)*d.sourceKernelBranch hE hmin hU psi (-1))-
    (d.sourceKernelBranch hE hmin hU theta (-1))⁻¹)*resolventTransform nu w

theorem evaluationSource_eq_normalized_difference (theta psi : Divisors ℕ) (nu : Measure ℝ) (w : ℂ) :
    d.evaluationSource hE hmin hU theta psi nu w=
      (d.evaluationNumerator hE hmin hU theta psi (kelvinCoordinate w)/
        d.sourceKernelBranch hE hmin hU theta (kelvinCoordinate w))*resolventTransform nu w := by
  unfold evaluationSource evaluationNumerator
  field_simp [d.sourceKernelBranch_ne_zero hE hmin hU theta (kelvinCoordinate w),
    d.sourceKernelBranch_ne_zero hE hmin hU theta (-1),d.sourceKernelBranch_ne_zero hE hmin hU psi (-1)]
  <;> ring

theorem analyticOnNhd_evaluationSource
    (hgap : Summable (fun g : ComplementaryGap E => g.width))
    (theta psi : Divisors ℕ) (nu : Measure ℝ) [IsFiniteMeasure nu]
    (hs : nu (compactSpectrum E)ᶜ=0) :
    AnalyticOnNhd ℂ (d.evaluationSource hE hmin hU theta psi nu) evaluationSourceDomain := by
  have hCT := (differentiableOn_cauchy_of_closed_carrier_support (isClosed_compactSpectrum hE hmin) nu hs).analyticOnNhd
    (isClosed_realCarrier (isClosed_compactSpectrum hE hmin)).isOpen_compl
  intro w hw
  have hT : AnalyticAt ℂ kelvinCoordinate w := (analyticAt_id.inv hw.1).sub analyticAt_const
  have htheta := (d.analyticOnNhd_sourceKernelBranch hE hmin hU hgap theta _ hw.2).comp hT
  have hpsi := (d.analyticOnNhd_sourceKernelBranch hE hmin hU hgap psi _ hw.2).comp hT
  change AnalyticAt ℂ (fun z =>
    (d.sourceKernelBranch hE hmin hU psi (kelvinCoordinate z)/
      (d.sourceKernelBranch hE hmin hU theta (kelvinCoordinate z)*d.sourceKernelBranch hE hmin hU psi (-1))-
      (d.sourceKernelBranch hE hmin hU theta (-1))⁻¹)*resolventTransform nu z) w
  exact ((hpsi.div (htheta.mul analyticAt_const)
    (mul_ne_zero (d.sourceKernelBranch_ne_zero hE hmin hU theta _) (d.sourceKernelBranch_ne_zero hE hmin hU psi (-1)))).sub
      analyticAt_const).mul (hCT w (evaluationSourceDomain_subset_resolvent hmin hw))

#print axioms Cantor.InverseSpectral.InfiniteAbel.isOpen_evaluationSourceDomain
#print axioms Cantor.InverseSpectral.InfiniteAbel.evaluationSourceDomain_subset_resolvent
#print axioms evaluationSource_eq_normalized_difference
#print axioms analyticOnNhd_evaluationSource

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
