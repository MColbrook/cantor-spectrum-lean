module

public import Cantor.InverseSpectral.InfiniteAbel.CriticalQuotientNorm
public import Cantor.InverseSpectral.InfiniteAbel.OriginalRegularContinuity

/-! # Actual full carrier limits of finite critical Green sums

Each actual pole is in a true physical gap. The Green kernel is
continuous and zero at every other carrier point. Actual reciprocal
continuity transports this full limit, without any nontangential or
finite-product boundary interchange assumption.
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

include hE hmin hU

theorem kelvinGreen_full_carrier_zero {p : ℝ} (hp : (p : ℂ)∈(realCarrier E)ᶜ)
    {t : ℝ} (ht : t∈compactSpectrum E) (ht0 : t≠0) :
    Tendsto (fun w=>originalDenjoyGreen d.original p (kelvinCoordinate w)) (𝓝 (t : ℂ)) (𝓝 0) := by
  have htC0 : (t : ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht0
  have hcarrier : kelvinCoordinate (t : ℂ)∈realCarrier E :=
    (mem_compactCarrier_iff_kelvinCoordinate htC0).mp ⟨by simp,ht⟩
  have hne : kelvinCoordinate (t : ℂ)≠(p : ℂ) := by
    intro h
    apply hp
    rw [←h]
    exact hcarrier
  have hGc := continuousAt_originalDenjoyGreen d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density hp hne
  have hTc : ContinuousAt kelvinCoordinate (t : ℂ) :=
    (continuousAt_id.inv₀ htC0).sub continuousAt_const
  have hzero := originalDenjoyGreen_zero_on_original d.enumeration d.original d.labels d.original_left d.original_right
    hmin p hcarrier
  simpa only [Function.comp_def,hzero] using (hGc.comp hTc).tendsto

theorem criticalGreenFiniteSum_full_carrier_zero (n : ℕ) {t : ℝ}
    (ht : t∈compactSpectrum E) (ht0 : t≠0) :
    Tendsto (fun w=>∑j∈Finset.range n,
      originalDenjoyGreen d.original (d.greenReference hE hmin hU j) (kelvinCoordinate w))
      (𝓝 (t : ℂ)) (𝓝 0) := by
  induction n with
  | zero => simpa only [Finset.range_zero,Finset.sum_empty] using (tendsto_const_nhds (x := (0 : ℝ)))
  | succ n ih =>
    have hJ := d.kelvinGreen_full_carrier_zero hE hmin hU
      (show (d.greenReference hE hmin hU n : ℂ)∈(realCarrier E)ᶜ from
        fun h=>(d.enumeration n).not_mem (d.greenReference_in_gap hE hmin hU n) h.2) ht ht0
    simpa only [Finset.sum_range_succ,zero_add] using ih.add hJ

#print axioms kelvinGreen_full_carrier_zero
#print axioms criticalGreenFiniteSum_full_carrier_zero

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
