module

public import Cantor.InverseSpectral.InfiniteAbel.RationalSlitLimits.LogLift
public import Cantor.InverseSpectral.InfiniteAbel.RationalSlitLimits.PhysicalRatio

/-! # Actual full two-sided limits of the rational logarithm ratio

The logarithms are matched to a local nonzero analytic Cauchy quotient.
Consequently their additive periods are retained, and the half jump is
the actual real sign of that quotient. No logarithmic boundary or
continuation premise is imposed on the constructed probabilities.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open UpperHalfPlane (upperHalfPlaneSet)
open scoped Topology BigOperators ComplexConjugate

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem exists_actual_rational_log_ratio_slit_limits
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) (theta psi : Divisors ℕ)
    (nuTheta nuPsi : ProbabilityMeasure ℝ)
    (hsTheta : (nuTheta:Measure ℝ) (compactSpectrum E)ᶜ=0)
    (hsPsi : (nuPsi:Measure ℝ) (compactSpectrum E)ᶜ=0)
    (hpTheta : ∀z : ℂ,z.im≠0 → resolventTransform (nuTheta:Measure ℝ) z=
      (∏'j,(z-(d.compactDivisorNode theta j:ℂ))/(z-(d.compactGreenReference hE hmin hU j:ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z)
    (hpPsi : ∀z : ℂ,z.im≠0 → resolventTransform (nuPsi:Measure ℝ) z=
      (∏'j,(z-(d.compactDivisorNode psi j:ℂ))/(z-(d.compactGreenReference hE hmin hU j:ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z)
    (k : ℕ) {r : ℝ} (hr : r∈(d.enumeration k).carrier)
    (hrTheta : r≠gapNode (d.enumeration k).left (d.enumeration k).right (theta k))
    (hrPsi : r≠gapNode (d.enumeration k).left (d.enumeration k).right (psi k)) :
    ∃a b : ℂ,
      Tendsto (fun z => d.greenRationalLog hE hmin hU psi z-d.greenRationalLog hE hmin hU theta z)
        (𝓝[upperHalfPlaneSet] (r:ℂ)) (𝓝 a) ∧
      Tendsto (fun z => d.greenRationalLog hE hmin hU psi z-d.greenRationalLog hE hmin hU theta z)
        (𝓝[{z : ℂ | z.im<0}] (r:ℂ)) (𝓝 b) ∧
      b=conj a ∧
      Complex.exp a=physicalDivisorCauchyRatio (nuTheta:Measure ℝ) (nuPsi:Measure ℝ) (r:ℂ) ∧
      Complex.exp ((b-a)/2)=
        physicalDivisorCauchyRatio (nuTheta:Measure ℝ) (nuPsi:Measure ℝ) (r:ℂ)/
          (‖physicalDivisorCauchyRatio (nuTheta:Measure ℝ) (nuPsi:Measure ℝ) (r:ℂ)‖:ℂ) := by
  obtain ⟨hQ,hQ0⟩ := d.physicalDivisorCauchyRatio_analyticAt_ne_zero hE hmin hU hmu hgap
    theta psi nuTheta nuPsi hsTheta hsPsi hpTheta hpPsi k hr hrTheta hrPsi
  have hL := (d.analyticOnNhd_greenRationalLog hE hmin hU hgap psi).sub
    (d.analyticOnNhd_greenRationalLog hE hmin hU hgap theta)
  obtain ⟨a,ha,hea⟩ := exists_full_upper_log_limit_of_analytic_nonzero_exponential hQ hQ0 hL
    (fun z hz => d.exp_rationalLogRatio_eq_physicalCauchyRatio hE hmin hU hmu hgap theta psi
      nuTheta nuPsi hsTheta hsPsi hpTheta hpPsi hz)
  have hc : ∀z : ℂ,z∉realRay 0 →
      d.greenRationalLog hE hmin hU psi (conj z)-d.greenRationalLog hE hmin hU theta (conj z)=
        conj (d.greenRationalLog hE hmin hU psi z-d.greenRationalLog hE hmin hU theta z) := by
    intro z hz
    rw [d.greenRationalLog_conj hE hmin hU hgap psi hz,
      d.greenRationalLog_conj hE hmin hU hgap theta hz,map_sub]
  have hreal : conj (physicalDivisorCauchyRatio (nuTheta:Measure ℝ) (nuPsi:Measure ℝ) (r:ℂ))=
      physicalDivisorCauchyRatio (nuTheta:Measure ℝ) (nuPsi:Measure ℝ) (r:ℂ) := by
    apply Complex.ext <;> simp [physicalDivisorCauchyRatio_im_real]
  refine ⟨a,conj a,ha,full_lower_log_limit_of_conjugation ha hc,rfl,hea,?_⟩
  rw [exp_half_conjugate_sub_eq_conj_div_norm,hea,hreal]

#print axioms exists_actual_rational_log_ratio_slit_limits

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
