module

public import Cantor.InverseSpectral.InfiniteAbel.NormalizedSourceUniqueness
public import Cantor.InverseSpectral.InfiniteAbel.KernelBoundaryModulus.MeasureRecovery

/-! # Actual boundary class equality determines the normalized source

The positive representing density transfers genuine L2 class equality
to Lebesgue almost everywhere on the actual carrier. The literal source
NT traces then give zero normalized numerator trace. The already proved
positive-measure analytic uniqueness supplies the full slit conclusion.
No boundary-to-interior uniqueness or trace representative is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem evaluationNumerator_zero_of_equal_boundary_classes
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E=>g.width)) (theta psi : Divisors ℕ)
    {w : ℝ→ℝ} (hwM : Measurable w)
    (hwrepr : volume.withDensity (fun t=>ENNReal.ofReal (w t))=compactCauchyMeasure mu)
    (hwpos : ∀ᵐt∂volume.restrict (compactSpectrum E),0<w t)
    {fTheta fPsi : ℝ→ℂ} (hfTheta : MemLp fTheta 2 (compactCauchyMeasure mu))
    (hfPsi : MemLp fPsi 2 (compactCauchyMeasure mu))
    (htTheta : ∀ᵐt∂volume.restrict (compactSpectrum E),
      HasUpperNontangentialTrace (d.sourceCompactBranch hE hmin hU theta) t (fTheta t))
    (htPsi : ∀ᵐt∂volume.restrict (compactSpectrum E),
      HasUpperNontangentialTrace (d.sourceCompactBranch hE hmin hU psi) t (fPsi t))
    (hbase : d.sourceKernelBranch hE hmin hU psi (-1)=d.sourceKernelBranch hE hmin hU theta (-1))
    (heq : hfPsi.toLp fPsi=hfTheta.toLp fTheta) :
    EqOn (d.evaluationNumerator hE hmin hU theta psi) 0 (realRay 0)ᶜ := by
  have hAE : fPsi=ᵐ[compactCauchyMeasure mu] fTheta := (MemLp.toLp_eq_toLp_iff hfPsi hfTheta).mp heq
  have hvol := ae_restrict_of_positive_density_ae hwM hwrepr hwpos hAE
  apply d.evaluationNumerator_zero_of_upper_zero_trace hE hmin hU hmu hgap theta psi
  filter_upwards [htTheta,htPsi,hvol] with t htheta hpsi hfg
  intro aperture ha
  have h := ((hpsi aperture ha).div_const (d.sourceKernelBranch hE hmin hU psi (-1))).sub
    ((htheta aperture ha).div_const (d.sourceKernelBranch hE hmin hU theta (-1)))
  rw [hbase,hfg,sub_self] at h
  convert! h using 1
  funext z
  simp only [evaluationNumerator,sourceCompactBranch,hbase]

theorem proportional_source_norms_of_equal_boundary_classes
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E=>g.width)) (theta psi : Divisors ℕ)
    {w : ℝ→ℝ} (hwM : Measurable w)
    (hwrepr : volume.withDensity (fun t=>ENNReal.ofReal (w t))=compactCauchyMeasure mu)
    (hwpos : ∀ᵐt∂volume.restrict (compactSpectrum E),0<w t)
    {fTheta fPsi : ℝ→ℂ} (hfTheta : MemLp fTheta 2 (compactCauchyMeasure mu))
    (hfPsi : MemLp fPsi 2 (compactCauchyMeasure mu))
    (htTheta : ∀ᵐt∂volume.restrict (compactSpectrum E),
      HasUpperNontangentialTrace (d.sourceCompactBranch hE hmin hU theta) t (fTheta t))
    (htPsi : ∀ᵐt∂volume.restrict (compactSpectrum E),
      HasUpperNontangentialTrace (d.sourceCompactBranch hE hmin hU psi) t (fPsi t))
    (hbase : d.sourceKernelBranch hE hmin hU psi (-1)=d.sourceKernelBranch hE hmin hU theta (-1))
    (heq : hfPsi.toLp fPsi=hfTheta.toLp fTheta) :
    ∃A : ℝ,0<A ∧ ∀z : ℂ,z∉realRay 0 →
      ‖d.sourceKernelBranch hE hmin hU theta z‖^2=A*‖d.sourceKernelBranch hE hmin hU psi z‖^2 :=
  d.proportional_source_norms_of_zero_evaluationNumerator hE hmin hU theta psi
    (d.evaluationNumerator_zero_of_equal_boundary_classes hE hmin hU hmu hgap theta psi
      hwM hwrepr hwpos hfTheta hfPsi htTheta htPsi hbase heq)

#print axioms evaluationNumerator_zero_of_equal_boundary_classes
#print axioms proportional_source_norms_of_equal_boundary_classes

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
