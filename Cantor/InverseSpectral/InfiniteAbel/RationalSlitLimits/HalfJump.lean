module

public import Cantor.InverseSpectral.InfiniteAbel.RationalSlitLimits.Limits
public import Cantor.InverseSpectral.InfiniteAbel.RationalSlitLimits.Sign

/-! # Exact rational half jump for the actual original divisors

The original harmonic measure and actual divisor probabilities discharge
every Cauchy-product and support premise. The conclusion retains the full
upper and lower logarithmic limits and the exact indicator parity needed
for the Abel character calculation. Neither a boundary branch choice nor
a reflectionless continuation of the ratio is assumed.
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

theorem exists_actual_rationalLog_ratio_half_jump
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) (theta psi : Divisors ℕ)
    (k : ℕ) {r : ℝ} (hr : r∈(d.enumeration k).carrier)
    (hrTheta : r≠gapNode (d.enumeration k).left (d.enumeration k).right (theta k))
    (hrPsi : r≠gapNode (d.enumeration k).left (d.enumeration k).right (psi k)) :
    ∃a b : ℂ,
      Tendsto (fun z => d.greenRationalLog hE hmin hU psi z-d.greenRationalLog hE hmin hU theta z)
        (𝓝[upperHalfPlaneSet] (r:ℂ)) (𝓝 a) ∧
      Tendsto (fun z => d.greenRationalLog hE hmin hU psi z-d.greenRationalLog hE hmin hU theta z)
        (𝓝[{z : ℂ | z.im<0}] (r:ℂ)) (𝓝 b) ∧
      b=conj a ∧
      Complex.exp ((b-a)/2)=Complex.exp ((Real.pi:ℂ)*I*
        ((if gapNode (d.enumeration k).left (d.enumeration k).right (psi k)<r then (1:ℝ) else 0)-
         (if gapNode (d.enumeration k).left (d.enumeration k).right (theta k)<r then (1:ℝ) else 0))) := by
  obtain ⟨nuTheta,hsTheta,hpTheta,_⟩ :=
    d.exists_actual_absolutelyContinuous_divisor_probability hE hmin hU hmu hgap theta
  obtain ⟨nuPsi,hsPsi,hpPsi,_⟩ :=
    d.exists_actual_absolutelyContinuous_divisor_probability hE hmin hU hmu hgap psi
  obtain ⟨a,b,ha,hb,hconj,_,hhalf⟩ := d.exists_actual_rational_log_ratio_slit_limits hE hmin hU
    hmu hgap theta psi nuTheta nuPsi hsTheta hsPsi hpTheta hpPsi k hr hrTheta hrPsi
  obtain ⟨B,hB,hfactor⟩ := d.physicalDivisorCauchyRatio_real_node_factorization hE hmin hU
    hmu hgap theta psi nuTheta nuPsi hsTheta hsPsi hpTheta hpPsi k hr hrTheta
  refine ⟨a,b,ha,hb,hconj,?_⟩
  rw [hhalf,hfactor]
  exact real_node_ratio_normalized_sign_exp hrTheta hrPsi hB

#print axioms exists_actual_rationalLog_ratio_half_jump

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
