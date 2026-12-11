module

public import Cantor.InverseSpectral.InfiniteAbel.GreenBoundarySeries.GapPoleSeries
public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenConjugation
public import Cantor.InverseSpectral.InfiniteAbel.KelvinNTTransport

/-! # Actual two-sided physical and compact Green-series zero traces

Genuine Green conjugation supplies the lower physical trace. The proved
reciprocal cone and Lebesgue-null-set transport then gives both compact
traces, with no assumed conformal boundary invariance. The original gap
geometry discharges the summability budget in the final wrappers.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal ComplexConjugate

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

include hE hmin hU

theorem originalGreen_series_two_sided_zero (p : ℕ→ℝ) (hp : ∀j,0≤p j)
    (hs : Summable (fun j=>originalDenjoyGreen d.original (p j) (-1))) :
    ∀ᵐx : ℝ∂volume.restrict E,
      (∀aperture : ℝ,0<aperture → Tendsto (fun z : ℂ=>∑'j,originalDenjoyGreen d.original (p j) z)
        (𝓝[upperNontangentialCone x aperture] (x : ℂ)) (𝓝 (0 : ℝ))) ∧
      (∀aperture : ℝ,0<aperture → Tendsto (fun z : ℂ=>∑'j,originalDenjoyGreen d.original (p j) z)
        (𝓝[lowerNontangentialCone x aperture] (x : ℂ)) (𝓝 (0 : ℝ))) := by
  have hup := (ae_restrict_iff' hE.measurableSet).mpr (d.originalGreen_series_upper_zero hE hmin hU p hp hs)
  filter_upwards [hup] with x hx
  refine ⟨hx,?_⟩
  intro aperture ha
  have ht := (hx aperture ha).comp (conj_lowerCone_tendsto_upperCone x aperture)
  apply ht.congr'
  exact Eventually.of_forall (fun z=>tsum_congr (fun j=>d.originalGreen_conj hE hmin hU (p j) z))

theorem originalGreen_closed_gap_series_two_sided_zero (p : ℕ→ℝ)
    (hp : ∀j,p j∈Icc (d.enumeration j).left (d.enumeration j).right) :
    ∀ᵐx : ℝ∂volume.restrict E,
      (∀aperture : ℝ,0<aperture → Tendsto (fun z : ℂ=>∑'j,originalDenjoyGreen d.original (p j) z)
        (𝓝[upperNontangentialCone x aperture] (x : ℂ)) (𝓝 (0 : ℝ))) ∧
      (∀aperture : ℝ,0<aperture → Tendsto (fun z : ℂ=>∑'j,originalDenjoyGreen d.original (p j) z)
        (𝓝[lowerNontangentialCone x aperture] (x : ℂ)) (𝓝 (0 : ℝ))) := by
  exact d.originalGreen_series_two_sided_zero hE hmin hU p
    (fun j=>(hmin.2 (d.enumeration j).left_mem).trans (hp j).1)
    (d.summable_originalGreen_closed_gap_poles hE hmin hU p hp)

theorem compactGreen_closed_gap_series_two_sided_zero (p : ℕ→ℝ)
    (hp : ∀j,p j∈Icc (d.enumeration j).left (d.enumeration j).right) :
    ∀ᵐt : ℝ∂volume.restrict (compactSpectrum E),
      (∀aperture : ℝ,0<aperture → Tendsto (fun w : ℂ=>∑'j,originalDenjoyGreen d.original (p j) (kelvinCoordinate w))
        (𝓝[upperNontangentialCone t aperture] (t : ℂ)) (𝓝 (0 : ℝ))) ∧
      (∀aperture : ℝ,0<aperture → Tendsto (fun w : ℂ=>∑'j,originalDenjoyGreen d.original (p j) (kelvinCoordinate w))
        (𝓝[lowerNontangentialCone t aperture] (t : ℂ)) (𝓝 (0 : ℝ))) := by
  exact ae_kelvin_nontangential_transport hE hmin
    (d.originalGreen_closed_gap_series_two_sided_zero hE hmin hU p hp)

#print axioms originalGreen_series_two_sided_zero
#print axioms originalGreen_closed_gap_series_two_sided_zero
#print axioms compactGreen_closed_gap_series_two_sided_zero

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
