module

public import Cantor.InverseSpectral.DirectCauchy.RadialLpTransfer

/-! # The proved consequence of an actual Denjoy harmonic majorant

If a genuine nonnegative harmonic majorant u has an integrable pth power
of its actual boundary cone maximal function, then its actual radial pth
power is integrable on the full comparison interval. A holomorphic F
dominated by u^p therefore has an integrable actual radial maximal norm
there. The separate construction of that majorant is explicitly not
assumed in the original spectral-set theorem.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Metric Set InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem radial_moment_lt_top_of_cone_moment {K : Set ℝ}
    (hK : IsClosed K) (hK01 : K⊆Icc (0:ℝ) 1) (h0 : 0∈K)
    {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀t∈K,∀r : ℝ,0<r → r≤1 →
      ENNReal.ofReal (kappa*r)≤volume (K∩Ioo (t-r) (t+r)))
    {u : ℂ→ℝ} (hu : HarmonicOnNhd u (realCarrier K)ᶜ)
    (hn : ∀z∈(realCarrier K)ᶜ,0≤u z) {p : ℝ} (hp : 0<p)
    (hcone : (∫⁻t in K,(coneMaximal u t)^p)<∞) :
    (∫⁻x in Icc (-1:ℝ) 2,(radialMaximal u x)^p)<∞ := by
  obtain ⟨C,hC,htransfer⟩ := exists_radial_Lp_transfer
  have hbound := htransfer K hK hK01 h0 kappa hk hden u hu hn p hp
  have hCpos : 0<C := lt_of_lt_of_le zero_lt_one hC
  have hC0 : ENNReal.ofReal C≠0 := (ENNReal.ofReal_pos.mpr hCpos).ne'
  have hCtop : ENNReal.ofReal C≠∞ := ENNReal.ofReal_ne_top
  have hprod : ENNReal.ofReal (kappa/8)*(∫⁻x in Icc (-1:ℝ) 2,
      (radialMaximal u x/ENNReal.ofReal C)^p)<∞ :=
    hbound.trans_lt (ENNReal.mul_lt_top (by norm_num) hcone)
  have hsmall : (∫⁻x in Icc (-1:ℝ) 2,
      (radialMaximal u x/ENNReal.ofReal C)^p)<∞ := by
    rcases ENNReal.mul_lt_top_iff.mp hprod with h | h | h
    · exact h.2
    · exact False.elim ((ENNReal.ofReal_pos.mpr (by positivity : 0<kappa/8)).ne' h)
    · rw [h];exact ENNReal.zero_lt_top
  have heq (x : ℝ) : (radialMaximal u x)^p=
      (ENNReal.ofReal C)^p*(radialMaximal u x/ENNReal.ofReal C)^p := by
    rw [←ENNReal.mul_rpow_of_nonneg _ _ hp.le,ENNReal.mul_div_cancel hC0 hCtop]
  simp_rw [heq]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp.le hCtop).ne]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le hCtop) hsmall

theorem radial_norm_le_majorant_power {F : ℂ→ℂ} {u : ℂ→ℝ} {p : ℝ} (hp : 0<p)
    (hu0 : ∀z∈UpperHalfPlane.upperHalfPlaneSet,0≤u z)
    (hmajorant : ∀z∈UpperHalfPlane.upperHalfPlaneSet,‖F z‖≤(u z)^p) (x : ℝ) :
    radialMaximal (fun z => ‖F z‖) x≤(radialMaximal u x)^p := by
  apply iSup_le
  intro y
  apply iSup_le
  intro hy
  have hz : (x:ℂ)+(y:ℂ)*I∈UpperHalfPlane.upperHalfPlaneSet := by simpa using hy
  have hb := ENNReal.ofReal_le_ofReal (hmajorant _ hz)
  rw [←ENNReal.ofReal_rpow_of_nonneg (hu0 _ hz) hp.le] at hb
  exact hb.trans (ENNReal.rpow_le_rpow
    (le_iSup_of_le y (le_iSup_of_le hy le_rfl)) hp.le)

theorem radial_norm_integral_lt_top_of_harmonic_majorant {K : Set ℝ}
    (hK : IsClosed K) (hK01 : K⊆Icc (0:ℝ) 1) (h0 : 0∈K)
    {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀t∈K,∀r : ℝ,0<r → r≤1 →
      ENNReal.ofReal (kappa*r)≤volume (K∩Ioo (t-r) (t+r)))
    {F : ℂ→ℂ} {u : ℂ→ℝ} (hu : HarmonicOnNhd u (realCarrier K)ᶜ)
    (hn : ∀z∈(realCarrier K)ᶜ,0≤u z) {p : ℝ} (hp : 0<p)
    (hcone : (∫⁻t in K,(coneMaximal u t)^p)<∞)
    (hmajorant : ∀z∈UpperHalfPlane.upperHalfPlaneSet,‖F z‖≤(u z)^p) :
    (∫⁻x in Icc (-1:ℝ) 2,radialMaximal (fun z => ‖F z‖) x)<∞ := by
  have hu0 : ∀z∈UpperHalfPlane.upperHalfPlaneSet,0≤u z := by
    intro z hz
    apply hn z
    intro hcarrier
    exact hz.ne' hcarrier.1
  exact (lintegral_mono (radial_norm_le_majorant_power hp hu0 hmajorant)).trans_lt
    (radial_moment_lt_top_of_cone_moment hK hK01 h0 hk hden hu hn hp hcone)

#print axioms radial_moment_lt_top_of_cone_moment
#print axioms radial_norm_le_majorant_power
#print axioms radial_norm_integral_lt_top_of_harmonic_majorant

end Cantor.InverseSpectral.DirectCauchy
