module

public import Cantor.InverseSpectral.InfiniteAbel.EvaluationBoundary.Actual
public import Cantor.InverseSpectral.InfiniteAbel.BoundaryClassSourceRecovery
public import Cantor.InverseSpectral.InfiniteAbel.ActualNodeRecovery
public import Cantor.InverseSpectral.InfiniteAbel.SheetRecovery.Recovery

/-! # Exact recovery from the two actual evaluation boundary witnesses

Actual L2 equality recovers the original supplied divisor measures via
their RN representations. Their genuine Cauchy products determine the
physical nodes, including endpoints. Normalized source uniqueness gives
the actual cut-norm proportionality, and the proved sheet/angle recovery
then determines the complete divisor. The class equalities here are
supporting conclusions of the separately proved real evaluation step.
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

theorem divisors_eq_of_equal_evaluation_boundary_classes
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E=>g.width)) (theta psi : Divisors ℕ)
    (b : EvaluationBoundaryData d hE hmin hU mu theta psi)
    (c : EvaluationBoundaryData d hE hmin hU mu psi theta)
    (hbase : d.sourceKernelBranch hE hmin hU psi (-1)=d.sourceKernelBranch hE hmin hU theta (-1))
    (hclass : b.psi_L2.toLp b.fPsi=b.theta_L2.toLp b.fTheta)
    (hcross : b.theta_L2.toLp b.fTheta=c.theta_L2.toLp c.fTheta) : theta=psi := by
  have hmeasures : (b.nu : Measure ℝ)=(c.nu : Measure ℝ) :=
    measure_eq_of_equal_toLp_moduli_two_densities (isClosed_compactSpectrum hE hmin).measurableSet
      b.w_measurable c.w_measurable b.w_nonneg c.w_nonneg b.density c.density b.w_positive
      (ae_iff.mpr b.support) (ae_iff.mpr c.support) b.absolutelyContinuousPart c.absolutelyContinuousPart
      b.theta_modulus c.theta_modulus b.theta_L2 c.theta_L2 hcross
  have hprodPsi : ∀z : ℂ,z.im≠0 → resolventTransform (b.nu : Measure ℝ) z=
      (∏'j,(z-(d.compactDivisorNode psi j : ℂ))/(z-(d.compactGreenReference hE hmin hU j : ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z := by
    intro z hz
    rw [hmeasures]
    exact c.product z hz
  have hnodes := d.actual_nodes_eq_of_same_divisor_probability hE hmin hU hmu hgap theta psi b.nu
    b.support b.product hprodPsi
  obtain ⟨A,hA,hcut⟩ := d.proportional_source_norms_of_equal_boundary_classes hE hmin hU hmu hgap theta psi
    b.w_measurable b.density b.w_positive b.theta_L2 b.psi_L2 b.theta_trace b.psi_trace hbase hclass
  exact d.divisors_eq_of_nodes_and_proportional_source_norms hE hmin hU hgap theta psi hA hcut hnodes

#print axioms divisors_eq_of_equal_evaluation_boundary_classes

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
