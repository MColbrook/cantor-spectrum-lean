module

public import Cantor.InverseSpectral.InfiniteAbel.KernelRatioSlit
public import Cantor.InverseSpectral.InfiniteAbel.RationalSlitLimits.HalfJump

/-! # Actual equal Abel characters give matching source-ratio slit limits

The genuine probability Cauchy quotient supplies the rational half-jump
internally. The previously proved Green half-jump and the literal Abel
character computation then construct the same nonzero full limit on
both sides. Only original data and actual equality of Abel coordinates
are inputs; no continuation or character-to-kernel premise remains.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter Metric MeasureTheory Set TauCeti UpperHalfPlane
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem exists_actual_kernel_ratio_matching_slit_limits
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    (theta psi : Divisors ℕ) (k : ℕ) {r : ℝ} (hr : r∈(d.enumeration k).carrier)
    (htheta : gapNode (d.enumeration k).left (d.enumeration k).right (theta k)≠r)
    (hpsi : gapNode (d.enumeration k).left (d.enumeration k).right (psi k)≠r)
    (heq : d.originalAbelMap hE hmin hU psi k=d.originalAbelMap hE hmin hU theta k) :
    ∃v : ℂ,v≠0 ∧
      Tendsto (fun z=>d.sourceKernelBranch hE hmin hU psi z/d.sourceKernelBranch hE hmin hU theta z)
        (𝓝[upperHalfPlaneSet] (r : ℂ)) (𝓝 v) ∧
      Tendsto (fun z=>d.sourceKernelBranch hE hmin hU psi z/d.sourceKernelBranch hE hmin hU theta z)
        (𝓝[{z : ℂ|z.im<0}] (r : ℂ)) (𝓝 v) := by
  obtain ⟨a,b,hplus,hminus,hconj,hjump⟩ :=
    d.exists_actual_rationalLog_ratio_half_jump hE hmin hU hmu hgap theta psi k hr (Ne.symm htheta) (Ne.symm hpsi)
  exact d.source_ratio_matching_limits_of_rational_half_jump hE hmin hU theta psi k hr htheta hpsi heq
    hplus hminus (by simpa only [ofReal_sub] using hjump)

#print axioms exists_actual_kernel_ratio_matching_slit_limits

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
