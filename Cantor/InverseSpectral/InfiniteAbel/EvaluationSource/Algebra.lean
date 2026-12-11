module

public import Cantor.InverseSpectral.InfiniteAbel.EvaluationSource.Basic
public import Cantor.InverseSpectral.InfiniteAbel.CriticalQuotientNorm

/-! # Exact actual Cauchy-product algebra for the evaluation source

The genuine nonreal divisor identity is extended to every point of the
actual source domain by actual off-carrier continuity. The expanded
evaluation source retains all normalization constants. A global branch
extension and a character cancellation are not assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem greenRationalProduct_kelvin_eq_compact_product
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) (theta : Divisors ℕ)
    {w : ℂ} (hw : w∈evaluationSourceDomain) :
    d.greenRationalProduct hE hmin hU theta (kelvinCoordinate w)=
      ∏'j,(w-(d.compactDivisorNode theta j:ℂ))/(w-(d.compactGreenReference hE hmin hU j:ℂ)) := by
  have hnot : kelvinCoordinate w≠-1 := by
    intro heq
    have hi : w⁻¹=0 := by dsimp only [kelvinCoordinate] at heq;linear_combination heq
    exact hw.1 (inv_eq_zero.mp hi)
  have h := d.greenRationalProduct_eq_compact_product hE hmin hU hgap theta hw.2 hnot
  have hInv : (kelvinCoordinate w+1)⁻¹=w := by simp only [kelvinCoordinate,sub_add_cancel,inv_inv]
  rw [hInv] at h
  simpa only [compactDivisorNode,compactGreenReference] using h

theorem divisor_cauchy_eq_greenRationalProduct_on_source
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) (theta : Divisors ℕ)
    (mu : Measure (compactSpectrum E)) [IsFiniteMeasure mu]
    (nu : Measure ℝ) [IsFiniteMeasure nu] (hs : nu (compactSpectrum E)ᶜ=0)
    (hprod : ∀z : ℂ,z.im≠0 → resolventTransform nu z=
      (∏'j,(z-(d.compactDivisorNode theta j:ℂ))/(z-(d.compactGreenReference hE hmin hU j:ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z)
    {w : ℂ} (hw : w∈evaluationSourceDomain) :
    resolventTransform nu w=d.greenRationalProduct hE hmin hU theta (kelvinCoordinate w)*
      resolventTransform (compactCauchyMeasure mu) w := by
  have hdirect (z : ℂ) (hz : z∈evaluationSourceDomain) (him : z.im≠0) :
      resolventTransform nu z=d.greenRationalProduct hE hmin hU theta (kelvinCoordinate z)*
        resolventTransform (compactCauchyMeasure mu) z := by
    rw [hprod z him,d.greenRationalProduct_kelvin_eq_compact_product hE hmin hU hgap theta hz]
  by_cases hwim : w.im≠0
  · exact hdirect w hw hwim
  have hwim0 : w.im=0 := not_ne_iff.mp hwim
  letI : IsFiniteMeasure (compactCauchyMeasure mu) := by
    change IsFiniteMeasure (mu.map Subtype.val)
    infer_instance
  have hK := isClosed_compactSpectrum hE hmin
  have hO := (isClosed_realCarrier hK).isOpen_compl
  have hNu := ((differentiableOn_cauchy_of_closed_carrier_support hK nu hs).analyticOnNhd hO)
    w (evaluationSourceDomain_subset_resolvent hmin hw)
  have hMu := ((differentiableOn_cauchy_of_closed_carrier_support hK (compactCauchyMeasure mu)
    (compactCauchyMeasure_null_compl hK.measurableSet mu)).analyticOnNhd hO)
      w (evaluationSourceDomain_subset_resolvent hmin hw)
  have hT : AnalyticAt ℂ kelvinCoordinate w := (analyticAt_id.inv hw.1).sub analyticAt_const
  have hR : AnalyticAt ℂ (fun z => d.greenRationalProduct hE hmin hU theta (kelvinCoordinate z)) w :=
    ((d.analyticOnNhd_greenRationalLog hE hmin hU hgap theta _ hw.2).cexp).comp hT
  have hRight := hR.continuousAt.mul hMu.continuousAt
  have hpath : Tendsto (fun t : ℝ => w+(t:ℂ)*I) (𝓝[>] (0:ℝ)) (𝓝 w) := by
    simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
      (((Complex.continuous_ofReal.tendsto 0).mul_const I).const_add w).mono_left nhdsWithin_le_nhds
  have heq : (fun t : ℝ => resolventTransform nu (w+(t:ℂ)*I))=ᶠ[𝓝[>] (0:ℝ)]
      (fun t => d.greenRationalProduct hE hmin hU theta (kelvinCoordinate (w+(t:ℂ)*I))*
        resolventTransform (compactCauchyMeasure mu) (w+(t:ℂ)*I)) := by
    filter_upwards [self_mem_nhdsWithin,hpath (isOpen_evaluationSourceDomain.mem_nhds hw)] with t ht htD
    have him : (w+(t:ℂ)*I).im≠0 := by
      simpa only [add_im,hwim0,mul_I_im,ofReal_re,zero_add] using ne_of_gt ht
    exact hdirect _ htD him
  exact tendsto_nhds_unique (hNu.continuousAt.tendsto.comp hpath) ((hRight.tendsto.comp hpath).congr' heq.symm)

theorem evaluationSource_eq_expanded_rational
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) (theta psi : Divisors ℕ)
    (mu : Measure (compactSpectrum E)) [IsFiniteMeasure mu]
    (nu : Measure ℝ) [IsFiniteMeasure nu] (hs : nu (compactSpectrum E)ᶜ=0)
    (hprod : ∀z : ℂ,z.im≠0 → resolventTransform nu z=
      (∏'j,(z-(d.compactDivisorNode theta j:ℂ))/(z-(d.compactGreenReference hE hmin hU j:ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z)
    {w : ℂ} (hw : w∈evaluationSourceDomain) :
    d.evaluationSource hE hmin hU theta psi nu w=
      d.evaluationNumerator hE hmin hU theta psi (kelvinCoordinate w)*
        d.greenRationalProduct hE hmin hU theta (kelvinCoordinate w)*
          resolventTransform (compactCauchyMeasure mu) w/
            d.sourceKernelBranch hE hmin hU theta (kelvinCoordinate w) := by
  rw [d.evaluationSource_eq_normalized_difference hE hmin hU theta psi nu w,
    d.divisor_cauchy_eq_greenRationalProduct_on_source hE hmin hU hgap theta mu nu hs hprod hw]
  ring

#print axioms greenRationalProduct_kelvin_eq_compact_product
#print axioms divisor_cauchy_eq_greenRationalProduct_on_source
#print axioms evaluationSource_eq_expanded_rational

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
