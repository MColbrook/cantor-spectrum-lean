module

public import Cantor.InverseSpectral.InfiniteAbel.CriticalQuotientNorm
public import Cantor.InverseSpectral.InfiniteAbel.GreenBoundAway
public import Cantor.InverseSpectral.InfiniteAbel.CompactExceptionMajorant
public import Cantor.InverseSpectral.DirectCauchy.CauchyMajorant.ActualOriginal

/-! # Constructed same-exponent global critical-division majorants

The actual Green bounds give multiplicative comparison off finite pole
neighborhoods. The genuinely analytic divided slopes are continuous
through those poles, so compact cancellation bounds the remaining set.
The actual original Cauchy majorant therefore supplies one exponent for
all finite divisions, with finite-dependent constants proved explicitly.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators Classical

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

def criticalReferenceSet (n : ℕ) : Finset ℂ :=
  (Finset.range n).image (fun j=>(d.compactGreenReference hE hmin hU j : ℂ))

theorem exists_criticalQuotient_comparison {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) (n : ℕ) {delta : ℝ} (hd : 0<delta) :
    ∃M : ℝ,0≤M ∧ ∀w∈(realCarrier (compactSpectrum E))ᶜ,
      (∀q∈(d.criticalReferenceSet hE hmin hU n : Set ℂ),delta≤dist w q) →
        d.criticalQuotientNorm hE hmin hU mu n w≤M*‖resolventTransform (compactCauchyMeasure mu) w‖ := by
  have hB (j : ℕ) : ∃M : ℝ,0≤M ∧ ∀w : ℂ,w≠0 →
      delta≤dist w (d.compactGreenReference hE hmin hU j : ℂ) →
        originalDenjoyGreen d.original (d.greenReference hE hmin hU j) (kelvinCoordinate w)≤M :=
    d.exists_kelvinGreen_bound_away hE hmin hU
      ((hmin.2 (d.enumeration j).left_mem).trans (d.greenReference_in_gap hE hmin hU j).1.le)
      (fun h=>(d.enumeration j).not_mem (d.greenReference_in_gap hE hmin hU j) h.2) hd
  choose B hB0 hBound using hB
  refine ⟨Real.exp (∑j∈Finset.range n,B j),(Real.exp_pos _).le,?_⟩
  intro w hw hDist
  have hw0 : w≠0 := by
    intro h
    apply hw
    rw [h]
    exact ⟨by simp,Or.inl rfl⟩
  have hjDist (j : ℕ) (hj : j<n) : delta≤dist w (d.compactGreenReference hE hmin hU j : ℂ) :=
    hDist _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩)
  have hne (j : ℕ) (hj : j<n) : w≠(d.compactGreenReference hE hmin hU j : ℂ) := by
    intro heq
    have h := hjDist j hj
    rw [heq,dist_self] at h
    linarith
  have hSum : (∑j∈Finset.range n,originalDenjoyGreen d.original (d.greenReference hE hmin hU j) (kelvinCoordinate w))≤
      ∑j∈Finset.range n,B j :=
    Finset.sum_le_sum (fun j hj=>hBound j w hw0 (hjDist j (Finset.mem_range.mp hj)))
  rw [d.criticalQuotientNorm_eq_raw hE hmin hU hmu n hw0 hne,mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hSum) (norm_nonneg _)

theorem exists_actual_criticalQuotient_power_majorants {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) :
    ∃alpha : ℝ,0<alpha ∧ ∀n : ℕ,∃H : ℂ→ℝ,
      HarmonicOnNhd H (realCarrier (compactSpectrum E))ᶜ ∧
      (∀w∈(realCarrier (compactSpectrum E))ᶜ,0≤H w) ∧
      ∀w∈(realCarrier (compactSpectrum E))ᶜ,(d.criticalQuotientNorm hE hmin hU mu n w)^alpha≤H w := by
  letI : Infinite (ComplementaryGap E) := Infinite.of_injective d.enumeration d.enumeration.injective
  letI : IsProbabilityMeasure mu := hmu.1
  letI : IsFiniteMeasure (compactCauchyMeasure mu) := by
    change IsFiniteMeasure (mu.map Subtype.val)
    infer_instance
  obtain ⟨alpha,ha,H,hH,hH0,hBase⟩ := actual_original_finite_measure_cauchy_power_majorant
    hE hmin hU d.densityConstant_pos d.density (compactCauchyMeasure mu)
    (compactCauchyMeasure_null_compl (isClosed_compactSpectrum hE hmin).measurableSet mu)
  refine ⟨alpha,ha,fun n=>?_⟩
  have hSO : (d.criticalReferenceSet hE hmin hU n : Set ℂ)⊆(realCarrier (compactSpectrum E))ᶜ := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    intro h
    exact d.compactGreenReference_not_mem hE hmin hU j (by simpa only [ofReal_re] using h.2)
  exact scalar_power_majorant_of_compact_exception_control
    (isClosed_realCarrier (isClosed_compactSpectrum hE hmin)).isOpen_compl
    (d.criticalReferenceSet hE hmin hU n).finite_toSet.isCompact hSO
    (d.continuousOn_criticalQuotientNorm hE hmin hU n)
    (d.criticalQuotientNorm_nonneg hE hmin hU mu n) ha hH hH0 hBase
    (fun delta hd=>d.exists_criticalQuotient_comparison hE hmin hU hmu n hd)

#print axioms exists_criticalQuotient_comparison
#print axioms exists_actual_criticalQuotient_power_majorants

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
