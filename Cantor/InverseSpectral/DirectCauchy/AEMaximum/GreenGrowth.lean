module

public import Cantor.InverseSpectral.InfiniteAbel.KelvinGreenNormalization
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

/-! # Actual logarithmic normalization supplies the outer barrier growth -/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter Set
open scoped Topology

theorem tendsto_atTop_of_logarithmic_normalization {g : ℂ → ℝ} {C : ℝ}
    (h : Tendsto (fun z : ℂ => g z-Real.log ‖z‖) (cobounded ℂ) (𝓝 C)) :
    Tendsto g (cobounded ℂ) atTop := by
  have hl : Tendsto (fun z : ℂ => Real.log ‖z‖) (cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop
  apply Filter.tendsto_atTop.mpr
  intro B
  filter_upwards [h.eventually (lt_mem_nhds (show C-1 < C by linarith)),
    hl.eventually_ge_atTop (B-C+1)] with z hz hz'
  linarith

#print axioms tendsto_atTop_of_logarithmic_normalization

end Cantor.InverseSpectral.DirectCauchy
