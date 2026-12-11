module

public import Cantor.InverseSpectral.DirectCauchy.IndicatorBoundaryComplement

/-! # Original hypotheses give actual indicator harmonic-measure boundary limits

All positive Dirichlet solutions in the open-set squeeze are constructed
from the original spectral set. Both limits hold along arbitrary planar
approaches for every actual point harmonic-measure family. The indicator
integral is the literal harmonic-measure integral identified in the
preceding module; no boundary-value assumption is added.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter Metric Set MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization.Boundary
open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

variable {E : Set ℝ} [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
  (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
  (hden : ∀x ∈ E, ∀r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
  (mu : ℂ → Measure (compactSpectrum E))
  (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p))

include hE hmin hU hk hden hmu

theorem actual_original_harmonic_measure_open_boundary_one {O : Set ℝ} (hO : IsOpen O)
    {c : ℝ} (hc : c∈compactSpectrum E) (hcO : c∈O) :
    Tendsto (fun p : ℂ => ((mu p).map Subtype.val).real O) (𝓝 (c:ℂ)) (𝓝 1) :=
  actual_harmonic_measure_open_boundary_one
    (actual_original_positive_dirichlet_solutions hE hmin hU hk hden) mu hmu hO hc hcO

theorem actual_original_harmonic_measure_boundary_zero_off_closure {O : Set ℝ}
    {c : ℝ} (hc : c∈compactSpectrum E) (hcO : c∉closure O) :
    Tendsto (fun p : ℂ => ((mu p).map Subtype.val).real O) (𝓝 (c:ℂ)) (𝓝 0) :=
  actual_harmonic_measure_boundary_zero_off_closure
    (actual_original_positive_dirichlet_solutions hE hmin hU hk hden) mu hmu hc hcO

#print axioms actual_original_harmonic_measure_open_boundary_one
#print axioms actual_original_harmonic_measure_boundary_zero_off_closure

end Cantor.InverseSpectral.DirectCauchy
