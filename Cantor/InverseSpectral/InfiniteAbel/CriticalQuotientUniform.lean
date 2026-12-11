module

public import Cantor.InverseSpectral.InfiniteAbel.CriticalQuotientMajorants
public import Cantor.InverseSpectral.InfiniteAbel.CriticalQuotientTrace
public import Cantor.InverseSpectral.DirectCauchy.Smirnov.ScalarUniform
public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasurePoint

/-! # One constructed global harmonic bound for every finite critical division

The actual same exponent, every-positive-power subharmonicity and common
integrable vertical traces discharge all hypotheses of the separately
checked scalar Smirnov theorem. Its one resulting harmonic integral
dominates every finite critical quotient independently of its finite
comparison constant. No infinite branch or evaluation identity is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem exists_actual_uniform_criticalQuotient_majorant {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) :
    ∃beta : ℝ,0<beta ∧ beta<1 ∧ ∃H : ℂ→ℝ,
      HarmonicOnNhd H (realCarrier (compactSpectrum E))ᶜ ∧
      (∀w∈(realCarrier (compactSpectrum E))ᶜ,0≤H w) ∧
      ∀n w,w∈(realCarrier (compactSpectrum E))ᶜ → (d.criticalQuotientNorm hE hmin hU mu n w)^beta≤H w := by
  letI : Infinite (ComplementaryGap E) := Infinite.of_injective d.enumeration d.enumeration.injective
  letI : IsProbabilityMeasure mu := hmu.1
  choose nu hnu using (fun p=>exists_actual_original_compact_point_harmonic_measure
    d.enumeration d.original d.labels d.original_left d.original_right hE hmin hU
    d.densityConstant_pos d.densityConstant_le_one d.density p)
  obtain ⟨alpha,ha,hmajorant⟩ := d.exists_actual_criticalQuotient_power_majorants hE hmin hU hmu
  obtain ⟨trace,htrace0,htraceI,hplus,hminus⟩ := d.exists_actual_common_criticalQuotient_trace hE hmin hU hmu
  obtain ⟨beta,hbeta,hba,hb1,Phi,hPhi,hfinVol,hfinMu,hL2,hLp,hH,hH0,hBound⟩ :=
    exists_actual_uniform_scalar_smirnov_majorant hE hmin hU d.densityConstant_pos d.density
      nu hnu mu hmu ha (fun n=>d.criticalQuotientNorm hE hmin hU mu n)
      (d.criticalQuotientNorm_nonneg hE hmin hU mu)
      (fun n beta hb=>d.subharmonicOn_criticalQuotientNorm_rpow hE hmin hU n hb)
      hmajorant htrace0 htraceI hplus hminus
  exact ⟨beta,hbeta,hb1,_,hH,hH0,hBound⟩

#print axioms exists_actual_uniform_criticalQuotient_majorant

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
