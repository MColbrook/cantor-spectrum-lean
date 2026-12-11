module

public import Cantor.InverseSpectral.InfiniteAbel.KelvinNullSets
public import Cantor.InverseSpectral.InfiniteAbel.KelvinCone

/-! # Actual two-sided almost-everywhere nontangential Kelvin transport

Both the cone-filter map and the Lebesgue exceptional-set transport are
proved. The one compactification point has zero Lebesgue measure. No
unstated conformal or boundary regularity hypothesis is used.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Set
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology

theorem ae_kelvin_nontangential_transport {A : Type*} [TopologicalSpace A]
    {E : Set ℝ} (hE : IsClosed E) (hmin : IsLeast E 0)
    {F : ℂ→A} {plus minus : ℝ→A}
    (htrace : ∀ᵐ(x : ℝ)∂volume.restrict E,
      (∀aperture : ℝ,0<aperture → Tendsto F
        (𝓝[upperNontangentialCone x aperture] (x : ℂ)) (𝓝 (plus x))) ∧
      (∀aperture : ℝ,0<aperture → Tendsto F
        (𝓝[lowerNontangentialCone x aperture] (x : ℂ)) (𝓝 (minus x)))) :
    ∀ᵐ(t : ℝ)∂volume.restrict (compactSpectrum E),
      (∀aperture : ℝ,0<aperture → Tendsto (fun w=>F (kelvinCoordinate w))
        (𝓝[upperNontangentialCone t aperture] (t : ℂ)) (𝓝 (minus (spectralDecompactification t)))) ∧
      (∀aperture : ℝ,0<aperture → Tendsto (fun w=>F (kelvinCoordinate w))
        (𝓝[lowerNontangentialCone t aperture] (t : ℂ)) (𝓝 (plus (spectralDecompactification t)))) := by
  have hzero : ∀ᵐ(t : ℝ)∂volume,t≠0 := by
    rw [ae_iff]
    simp
  filter_upwards [ae_spectralDecompactification_restrict hE hmin htrace,
    ae_restrict_of_ae hzero] with t ht ht0
  obtain ⟨hplus,hminus⟩ := ht ht0
  constructor
  · intro aperture ha
    exact (hminus (2*(aperture+1)) (by positivity)).comp (kelvin_upperCone_tendsto_lower ht0 ha.le)
  · intro aperture ha
    exact (hplus (2*(aperture+1)) (by positivity)).comp (kelvin_lowerCone_tendsto_upper ht0 ha.le)

#print axioms ae_kelvin_nontangential_transport

end Cantor.InverseSpectral.InfiniteAbel
