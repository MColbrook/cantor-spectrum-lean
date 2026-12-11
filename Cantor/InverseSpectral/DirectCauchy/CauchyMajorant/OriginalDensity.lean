module

public import Cantor.InverseSpectral.DirectCauchy.OriginalHarmonicDensity

/-! # The actual compact carrier density at all radii up to two

For radii up to one this is the proved compactification density. For
larger radii monotonicity of the actual carrier ball and the bound r≤2
lose only the explicit factor two. No new geometric assumption is used.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal

theorem compactSpectrum_density_real_upto_two {E : Set ℝ}
    (hE : IsClosed E) (hmin : IsLeast E 0) {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r))) :
    ∀c∈compactSpectrum E,∀r : ℝ,0<r → r≤2 →
      (kappa^2/200)*r≤volume.real (compactSpectrum E∩ball c r) := by
  have hK := isCompact_compactSpectrum hE hmin
  have hsmall (c : ℝ) (hc : c∈compactSpectrum E) (r : ℝ) (hr : 0<r) (hr1 : r≤1) :
      (kappa^2/100)*r≤volume.real (compactSpectrum E∩ball c r) := by
    have ht := compactSpectrum_density hE hmin hk hk1 hden hc hr hr1
    have hreal := ENNReal.toReal_mono
      (measure_ne_top_of_subset inter_subset_left hK.measure_lt_top.ne) ht
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    simpa only [Real.ball_eq_Ioo,Measure.real] using! hreal
  intro c hc r hr hr2
  by_cases hr1 : r≤1
  · have hs := hsmall c hc r hr hr1
    nlinarith [sq_nonneg kappa]
  · have h1r : (1:ℝ)≤r := (lt_of_not_ge hr1).le
    have hsub : compactSpectrum E∩ball c 1⊆compactSpectrum E∩ball c r := by
      intro t ht
      exact ⟨ht.1,ball_subset_ball h1r ht.2⟩
    have hm := measureReal_mono (μ:=volume) hsub
      (measure_ne_top_of_subset inter_subset_left hK.measure_lt_top.ne)
    have hs := hsmall c hc 1 zero_lt_one le_rfl
    nlinarith [sq_nonneg kappa]

#print axioms compactSpectrum_density_real_upto_two

end Cantor.InverseSpectral.DirectCauchy
