module

public import Cantor.InverseSpectral.DirectCauchy.Smirnov.VerticalTrace
public import Cantor.InverseSpectral.DirectCauchy.Smirnov.LiteralExtension
public import Cantor.InverseSpectral.DirectCauchy.RpowDamping

/-! # The damped positive part has an actual zero approach trace

Only the selected approach's genuine F-limit is used. The lower bound
for the literal harmonic integral is a full carrier limit derived from
extended lower semicontinuity. No full upper trace of F is inferred.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter Metric Set TauCeti InnerProductSpace MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization.Boundary
open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal

theorem actual_original_damped_approach_trace_zero {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (mu : ℂ→Measure (compactSpectrum E))
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p))
    (nu : Measure (compactSpectrum E))
    (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    {Phi : compactSpectrum E→ℝ≥0∞} (hPhi : LowerSemicontinuous Phi)
    (hfinite : ∀ᵐx∂nu,Phi x<∞) (hi : Integrable (fun x => (Phi x).toReal) nu)
    {F : ℂ→ℂ} {U : ℂ→ℝ} (hU0 : ∀z∈(realCarrier (compactSpectrum E))ᶜ,0≤U z)
    {beta epsilon : ℝ} (hb : 0<beta) (he : 0≤epsilon)
    (c : compactSpectrum E) (hc : Phi c≠∞)
    {approach : ℝ→ℂ}
    (happroach : Tendsto approach (𝓝[>] 0) (𝓝[(realCarrier (compactSpectrum E))ᶜ] (c.val:ℂ)))
    {a : ℂ} (hF : Tendsto (fun eta => F (approach eta)) (𝓝[>] 0) (𝓝 a))
    (ha : ‖a‖^beta≤(Phi c).toReal) :
    Tendsto (fun eta : ℝ => max (‖F (approach eta)‖^beta-
      boundaryHarmonicIntegral mu (fun x => (Phi x).toReal) (approach eta)-
      epsilon*U (approach eta)) 0) (𝓝[>] 0) (𝓝 0) := by
  have hcPow : Continuous (fun z : ℂ => ‖z‖^beta) :=
    continuous_norm.rpow_const (fun _ => Or.inr hb.le)
  have hnorm : Tendsto (fun eta => ‖F (approach eta)‖^beta)
      (𝓝[>] 0) (𝓝 (‖a‖^beta)) := hcPow.continuousAt.tendsto.comp hF
  have hlower (b : ℝ) (hb' : b<(Phi c).toReal) :
      ∀ᶠeta : ℝ in 𝓝[>] 0,b≤boundaryHarmonicIntegral mu (fun x => (Phi x).toReal) (approach eta) :=
    happroach.eventually (actual_original_harmonic_integral_lower_boundary_ennreal
      hE hmin hU hk hden mu hmu nu hnu hPhi hfinite hi c hc hb')
  have hnonneg : ∀ᶠeta : ℝ in 𝓝[>] 0,0≤U (approach eta) := by
    filter_upwards [happroach.eventually self_mem_nhdsWithin] with eta heta
    exact hU0 _ heta
  exact tendsto_damped_positive_part_zero hnorm ha hlower he hnonneg

#print axioms actual_original_damped_approach_trace_zero

end Cantor.InverseSpectral.DirectCauchy
