module

public import Cantor.InverseSpectral.DirectCauchy.Smirnov.DampedTrace
public import Cantor.InverseSpectral.DirectCauchy.HolomorphicNormPower

/-! # Genuine Smirnov majorization from nontangential trace data

The positive part of the damped difference is actually subharmonic and
bounded. Its two almost-everywhere vertical zero traces are derived from
the actual nontangential F-traces and full lower harmonic traces. The
proved vertical maximum principle removes that positive part. Sending
the positive damping coefficient to zero gives the literal domination.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter Metric Set TauCeti InnerProductSpace MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization.Boundary
open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal

theorem actual_original_smirnov_majorization_with_data {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hunbounded : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (mu : ℂ→Measure (compactSpectrum E))
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p))
    (nu : Measure (compactSpectrum E))
    (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F (realCarrier (compactSpectrum E))ᶜ)
    {alpha beta : ℝ} (hb : 0<beta) (hba : beta<alpha)
    {U : ℂ→ℝ} (hUh : HarmonicOnNhd U (realCarrier (compactSpectrum E))ᶜ)
    (hU0 : ∀z∈(realCarrier (compactSpectrum E))ᶜ,0≤U z)
    (hmajorant : ∀z∈(realCarrier (compactSpectrum E))ᶜ,‖F z‖^alpha≤U z)
    {plus minus : ℝ→ℂ}
    (hplus : ∀ᵐx∂volume.restrict (compactSpectrum E),HasUpperNontangentialTrace F x (plus x))
    (hminus : ∀ᵐx∂volume.restrict (compactSpectrum E),HasLowerNontangentialTrace F x (minus x))
    {Phi : ℝ→ℝ≥0∞} (hPhi : LowerSemicontinuous Phi)
    (hfiniteNu : ∀ᵐx∂nu,Phi x.val<∞)
    (hint : Integrable (fun x : compactSpectrum E => (Phi x.val).toReal) nu)
    (hfiniteK : ∀ᵐx∂volume.restrict (compactSpectrum E),Phi x<∞)
    (hbound : ∀ᵐx∂volume.restrict (compactSpectrum E),
      ‖plus x‖^beta≤(Phi x).toReal ∧ ‖minus x‖^beta≤(Phi x).toReal) :
    ∀p∈(realCarrier (compactSpectrum E))ᶜ,
      ‖F p‖^beta≤boundaryHarmonicIntegral mu
        (fun x : compactSpectrum E => (Phi x.val).toReal) p := by
  let H : ℂ→ℝ := boundaryHarmonicIntegral mu
    (fun x : compactSpectrum E => (Phi x.val).toReal)
  have hPhiK : LowerSemicontinuous (fun x : compactSpectrum E => Phi x.val) :=
    hPhi.comp continuous_subtype_val
  have hOmega : IsOpen (realCarrier (compactSpectrum E))ᶜ :=
    (isClosed_realCarrier (isClosed_compactSpectrum hE hmin)).isOpen_compl
  obtain ⟨hHh,hHi,hHpos⟩ := actual_original_boundary_harmonic_integral
    hE hmin hunbounded hk hden mu hmu nu hnu hint
  have hH0 : ∀p∈(realCarrier (compactSpectrum E))ᶜ,0≤H p :=
    hHpos (Eventually.of_forall (fun x => ENNReal.toReal_nonneg))
  have hpow : SubharmonicOn (fun z => ‖F z‖^beta) (realCarrier (compactSpectrum E))ᶜ :=
    holomorphic_norm_rpow_subharmonicOn hOmega hF hb
  have hdamped (epsilon : ℝ) (he : 0<epsilon) :
      ∀p∈(realCarrier (compactSpectrum E))ᶜ,‖F p‖^beta≤H p+epsilon*U p := by
    let v : ℂ→ℝ := fun z => max (‖F z‖^beta-H z-epsilon*U z) 0
    have hv : SubharmonicOn v (realCarrier (compactSpectrum E))ᶜ := by
      exact ((hpow.sub_harmonicOnNhd hHh hOmega).sub_harmonicOnNhd
        (hUh.const_smul (c:=epsilon)) hOmega).sup
          (harmonicOnNhd_const 0).subharmonicOn hOmega
    have hv0 : ∀p∈(realCarrier (compactSpectrum E))ᶜ,0≤v p := fun p hp => le_max_right _ _
    obtain ⟨C,hC,hCv⟩ := exists_uniform_damped_norm_power_bound hb hba he hmajorant hH0
    have hplusV : ∀ᵐ(x : ℝ)∂volume.restrict (compactSpectrum E),
        Tendsto (fun eta : ℝ => v ((x:ℂ)+(eta:ℂ)*I)) (𝓝[>] 0) (𝓝 0) := by
      filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (isClosed_compactSpectrum hE hmin).measurableSet,
        hplus,hfiniteK,hbound] with x hx hxplus hxfinite hxb
      exact actual_original_damped_approach_trace_zero hE hmin hunbounded hk hden
        mu hmu nu hnu hPhiK hfiniteNu hint hU0 hb he.le ⟨x,hx⟩ hxfinite.ne
        (upper_vertical_tendsto_carrier_complement (compactSpectrum E) x)
        hxplus.tendsto_vertical hxb.1
    have hminusV : ∀ᵐ(x : ℝ)∂volume.restrict (compactSpectrum E),
        Tendsto (fun eta : ℝ => v ((x:ℂ)-(eta:ℂ)*I)) (𝓝[>] 0) (𝓝 0) := by
      filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (isClosed_compactSpectrum hE hmin).measurableSet,
        hminus,hfiniteK,hbound] with x hx hxmin hxfinite hxb
      exact actual_original_damped_approach_trace_zero hE hmin hunbounded hk hden
        mu hmu nu hnu hPhiK hfiniteNu hint hU0 hb he.le ⟨x,hx⟩ hxfinite.ne
        (lower_vertical_tendsto_carrier_complement (compactSpectrum E) x)
        hxmin.tendsto_vertical hxb.2
    have hmax := actual_original_nonnegative_subharmonic_vertical_maximum
      hE hmin hunbounded hk hden hv hv0 hCv hplusV hminusV
    intro p hp
    have hpos := (le_max_left (‖F p‖^beta-H p-epsilon*U p) 0).trans (hmax p hp)
    linarith
  intro p hp
  have ht : Tendsto (fun epsilon : ℝ => H p+epsilon*U p) (𝓝[>] 0) (𝓝 (H p)) := by
    have hid : Tendsto (fun epsilon : ℝ => epsilon) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul,add_zero] using tendsto_const_nhds.add (hid.mul_const (U p))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with epsilon he
  exact hdamped epsilon he p hp

#print axioms actual_original_smirnov_majorization_with_data

end Cantor.InverseSpectral.DirectCauchy
