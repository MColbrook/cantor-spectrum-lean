module

public import Cantor.InverseSpectral.DirectCauchy.Smirnov.Majorization

/-! # Actual scalar Smirnov majorization from a common boundary norm

This adapts the checked Majorization proof by AI agent
`/root/interval_merging`. Its only use of global holomorphy was to prove
subharmonicity of the selected norm power. Here that actual scalar
subharmonicity is supplied explicitly. All damping, actual lower
harmonic traces and the vertical maximum principle remain proved.
No globally holomorphic function with the prescribed local norm is
postulated.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter Metric Set TauCeti InnerProductSpace MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization.Boundary
open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal

theorem actual_original_scalar_smirnov_with_data {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (mu : ℂ→Measure (compactSpectrum E))
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p))
    (nu : Measure (compactSpectrum E)) (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    {u : ℂ→ℝ} (hu0 : ∀z,0≤u z) {alpha beta : ℝ} (hb : 0<beta) (hba : beta<alpha)
    (hpow : SubharmonicOn (fun z => u z^beta) (realCarrier (compactSpectrum E))ᶜ)
    {U : ℂ→ℝ} (hUh : HarmonicOnNhd U (realCarrier (compactSpectrum E))ᶜ)
    (hU0 : ∀z∈(realCarrier (compactSpectrum E))ᶜ,0≤U z)
    (hmajorant : ∀z∈(realCarrier (compactSpectrum E))ᶜ,u z^alpha≤U z)
    {trace : ℝ→ℝ} (htrace0 : ∀x,0≤trace x)
    (hplus : ∀ᵐ(x : ℝ)∂volume.restrict (compactSpectrum E),
      Tendsto (fun eta : ℝ => u ((x:ℂ)+(eta:ℂ)*I)) (𝓝[>] 0) (𝓝 (trace x)))
    (hminus : ∀ᵐ(x : ℝ)∂volume.restrict (compactSpectrum E),
      Tendsto (fun eta : ℝ => u ((x:ℂ)-(eta:ℂ)*I)) (𝓝[>] 0) (𝓝 (trace x)))
    {Phi : ℝ→ℝ≥0∞} (hPhi : LowerSemicontinuous Phi)
    (hfiniteNu : ∀ᵐx∂nu,Phi x.val<∞)
    (hint : Integrable (fun x : compactSpectrum E => (Phi x.val).toReal) nu)
    (hfiniteK : ∀ᵐx∂volume.restrict (compactSpectrum E),Phi x<∞)
    (hbound : ∀ᵐx∂volume.restrict (compactSpectrum E),trace x^beta≤(Phi x).toReal) :
    ∀p∈(realCarrier (compactSpectrum E))ᶜ,u p^beta≤boundaryHarmonicIntegral mu
      (fun x : compactSpectrum E => (Phi x.val).toReal) p := by
  let H : ℂ→ℝ := boundaryHarmonicIntegral mu (fun x : compactSpectrum E => (Phi x.val).toReal)
  have hPhiK : LowerSemicontinuous (fun x : compactSpectrum E => Phi x.val) :=
    hPhi.comp continuous_subtype_val
  have hOmega : IsOpen (realCarrier (compactSpectrum E))ᶜ :=
    (isClosed_realCarrier (isClosed_compactSpectrum hE hmin)).isOpen_compl
  obtain ⟨hHh,hHi,hHpos⟩ := actual_original_boundary_harmonic_integral
    hE hmin hU hk hden mu hmu nu hnu hint
  have hH0 : ∀p∈(realCarrier (compactSpectrum E))ᶜ,0≤H p :=
    hHpos (Eventually.of_forall (fun x => ENNReal.toReal_nonneg))
  have hnorm (z : ℂ) : ‖(u z:ℂ)‖=u z := by
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hu0 z)]
  have hmajorantF : ∀z∈(realCarrier (compactSpectrum E))ᶜ,‖(u z:ℂ)‖^alpha≤U z := by
    simpa only [hnorm] using hmajorant
  have hdamped (epsilon : ℝ) (he : 0<epsilon) :
      ∀p∈(realCarrier (compactSpectrum E))ᶜ,u p^beta≤H p+epsilon*U p := by
    let v : ℂ→ℝ := fun z => max (u z^beta-H z-epsilon*U z) 0
    have hv : SubharmonicOn v (realCarrier (compactSpectrum E))ᶜ := by
      exact ((hpow.sub_harmonicOnNhd hHh hOmega).sub_harmonicOnNhd
        (hUh.const_smul (c:=epsilon)) hOmega).sup
          (harmonicOnNhd_const 0).subharmonicOn hOmega
    have hv0 : ∀p∈(realCarrier (compactSpectrum E))ᶜ,0≤v p := fun p hp => le_max_right _ _
    obtain ⟨C,hC,hCvF⟩ := exists_uniform_damped_norm_power_bound hb hba he hmajorantF hH0
    have hCv : ∀p∈(realCarrier (compactSpectrum E))ᶜ,v p≤C := by
      simpa only [hnorm] using hCvF
    have hplusV : ∀ᵐ(x : ℝ)∂volume.restrict (compactSpectrum E),
        Tendsto (fun eta : ℝ => v ((x:ℂ)+(eta:ℂ)*I)) (𝓝[>] 0) (𝓝 0) := by
      filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (isClosed_compactSpectrum hE hmin).measurableSet,
        hplus,hfiniteK,hbound] with x hx hxplus hxfinite hxb
      have ht := actual_original_damped_approach_trace_zero hE hmin hU hk hden
        mu hmu nu hnu hPhiK hfiniteNu hint (F:=fun z => (u z:ℂ)) hU0 hb he.le
        ⟨x,hx⟩ hxfinite.ne (upper_vertical_tendsto_carrier_complement (compactSpectrum E) x)
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hxplus)
        (by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (htrace0 x)] using hxb)
      simpa only [hnorm] using! ht
    have hminusV : ∀ᵐ(x : ℝ)∂volume.restrict (compactSpectrum E),
        Tendsto (fun eta : ℝ => v ((x:ℂ)-(eta:ℂ)*I)) (𝓝[>] 0) (𝓝 0) := by
      filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (isClosed_compactSpectrum hE hmin).measurableSet,
        hminus,hfiniteK,hbound] with x hx hxmin hxfinite hxb
      have ht := actual_original_damped_approach_trace_zero hE hmin hU hk hden
        mu hmu nu hnu hPhiK hfiniteNu hint (F:=fun z => (u z:ℂ)) hU0 hb he.le
        ⟨x,hx⟩ hxfinite.ne (lower_vertical_tendsto_carrier_complement (compactSpectrum E) x)
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hxmin)
        (by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (htrace0 x)] using hxb)
      simpa only [hnorm] using! ht
    have hmax := actual_original_nonnegative_subharmonic_vertical_maximum
      hE hmin hU hk hden hv hv0 hCv hplusV hminusV
    intro p hp
    have ht := (le_max_left (u p^beta-H p-epsilon*U p) 0).trans (hmax p hp)
    linarith
  intro p hp
  have ht : Tendsto (fun epsilon : ℝ => H p+epsilon*U p) (𝓝[>] 0) (𝓝 (H p)) := by
    have hid : Tendsto (fun epsilon : ℝ => epsilon) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul,add_zero] using tendsto_const_nhds.add (hid.mul_const (U p))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with epsilon he
  exact hdamped epsilon he p hp

#print axioms actual_original_scalar_smirnov_with_data

end Cantor.InverseSpectral.DirectCauchy
