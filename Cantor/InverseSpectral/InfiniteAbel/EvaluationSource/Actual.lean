module

public import Cantor.InverseSpectral.InfiniteAbel.EvaluationSource.Infinity
public import Cantor.InverseSpectral.InfiniteAbel.EvaluationSource.Algebra

/-! # Actual divisor probability supplies the full evaluation-source data

The core lemmas retain a supplied measure witness. This existential
wrapper constructs one using the proved actual divisor AC theorem;
it does not assert that the slit-domain source has already been glued.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Bornology Complex Filter MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem exists_actual_evaluation_source_data
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) (theta psi : Divisors ℕ) :
    ∃nu : ProbabilityMeasure ℝ,(nu:Measure ℝ) (compactSpectrum E)ᶜ=0 ∧ (nu:Measure ℝ)≪volume ∧
      (∀z : ℂ,z.im≠0 → resolventTransform (nu:Measure ℝ) z=
        (∏'j,(z-(d.compactDivisorNode theta j:ℂ))/(z-(d.compactGreenReference hE hmin hU j:ℂ)))*
          resolventTransform (compactCauchyMeasure mu) z) ∧
      AnalyticOnNhd ℂ (d.evaluationSource hE hmin hU theta psi (nu:Measure ℝ)) evaluationSourceDomain ∧
      Tendsto (fun w : ℂ => w*d.evaluationSource hE hmin hU theta psi (nu:Measure ℝ) w) (cobounded ℂ) (𝓝 0) ∧
      ∀w∈evaluationSourceDomain,d.evaluationSource hE hmin hU theta psi (nu:Measure ℝ) w=
        d.evaluationNumerator hE hmin hU theta psi (kelvinCoordinate w)*
          d.greenRationalProduct hE hmin hU theta (kelvinCoordinate w)*
            resolventTransform (compactCauchyMeasure mu) w/
              d.sourceKernelBranch hE hmin hU theta (kelvinCoordinate w) := by
  letI : IsProbabilityMeasure mu := hmu.1
  obtain ⟨nu,hs,hprod,hACpart,hAC⟩ := d.exists_actual_absolutelyContinuous_divisor_probability hE hmin hU hmu hgap theta
  exact ⟨nu,hs,hAC,hprod,d.analyticOnNhd_evaluationSource hE hmin hU hgap theta psi (nu:Measure ℝ) hs,
    d.tendsto_mul_evaluationSource_cobounded hE hmin hU hgap theta psi (nu:Measure ℝ) hs,
    fun w hw => d.evaluationSource_eq_expanded_rational hE hmin hU hgap theta psi mu (nu:Measure ℝ) hs hprod hw⟩

#print axioms exists_actual_evaluation_source_data

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
