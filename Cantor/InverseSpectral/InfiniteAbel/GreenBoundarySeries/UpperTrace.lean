module

public import Cantor.InverseSpectral.InfiniteAbel.GreenBoundarySeries.BoundarySeries
public import Cantor.InverseSpectral.DirectCauchy.CauchyBoundary.NontangentialImaginary
public import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Fatou.Basic

/-! # Genuine zero non-tangential trace of the summable actual Green series

The actual weighted L1 boundary series and its proved Poisson identity
allow canonical Fatou to be applied. Every boundary summand is zero on
the original spectral set, so the resulting common almost-everywhere
trace is zero, simultaneously for every positive aperture.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

include hE hmin hU

theorem originalGreen_series_upper_zero (p : ℕ→ℝ) (hp : ∀j,0≤p j)
    (hs : Summable (fun j=>originalDenjoyGreen d.original (p j) (-1))) :
    ∀ᵐx : ℝ,x∈E → ∀aperture : ℝ,0<aperture →
      Tendsto (fun z : ℂ=>∑'j,originalDenjoyGreen d.original (p j) z)
        (𝓝[upperNontangentialCone x aperture] (x : ℂ)) (𝓝 (0 : ℝ)) := by
  obtain ⟨hg,hg0⟩ := d.greenBoundarySeries_integrable_and_zero hE hmin hU p hp hs
  have hgC : Integrable (fun x=>(d.greenBoundarySeries p x : ℂ)) upperHalfPlanePoissonMeasure := hg.ofReal
  have hnt := ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegralFun hgC
  filter_upwards [hnt] with x hx hxE aperture ha
  have ht := (Complex.continuous_re.continuousAt.tendsto.comp (hx (aperture+1))).mono_left
    (upperCone_filter_le_canonical x aperture)
  have ht0 : Tendsto (fun z : ℂ=>(upperHalfPlanePoissonIntegralFun
      (fun t=>(d.greenBoundarySeries p t : ℂ)) z).re)
      (𝓝[upperNontangentialCone x aperture] (x : ℂ)) (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def,ofReal_re,hg0 x hxE] using ht
  apply ht0.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (d.originalGreen_series_eq_poisson hE hmin hU p hp hs hz.1).symm

#print axioms originalGreen_series_upper_zero

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
