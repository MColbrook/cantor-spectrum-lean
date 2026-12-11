module

public import Cantor.InverseSpectral.InfiniteAbel.KelvinCoordinates
public import Cantor.InverseSpectral.DirectCauchy.NontangentialClass

/-! # Genuine reciprocal transport of both nontangential cone filters

Near any nonzero real boundary point, inversion changes the half-plane
and enlarges a cone of aperture a by at most 2(a+1). The bound follows
from the exact difference and imaginary-part formulas, not an assumed
conformal invariance of boundary traces.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ComplexConjugate

theorem kelvin_upperCone_mem_lower {t aperture : ℝ} (ht : t≠0) (ha : 0≤aperture)
    {z : ℂ} (hz : z∈upperNontangentialCone t aperture) (hnear : dist z (t : ℂ)< |t|) :
    kelvinCoordinate z∈lowerNontangentialCone (spectralDecompactification t) (2*(aperture+1)) := by
  have htC : (t : ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht
  have hz0 : z≠0 := fun h=>by simpa only [h,zero_im,lt_self_iff_false] using hz.1
  have htpos : 0< |t| := abs_pos.mpr ht
  have hnpos : 0<‖z‖ := norm_pos_iff.mpr hz0
  have hspos : 0<‖z‖^2 := sq_pos_of_pos hnpos
  have him : (kelvinCoordinate z).im= -z.im/(‖z‖^2) := by
    simp only [kelvinCoordinate,sub_im,one_im,sub_zero,Complex.inv_im,Complex.normSq_eq_norm_sq]
  have hform : kelvinCoordinate z-(spectralDecompactification t : ℂ)=
      ((t : ℂ)-z)/((t : ℂ)*z) := by
    simp only [kelvinCoordinate,spectralDecompactification,ofReal_sub,ofReal_inv,ofReal_one]
    field_simp [htC,hz0]
    <;> ring
  have hnorm : ‖kelvinCoordinate z-(spectralDecompactification t : ℂ)‖=
      ‖z-(t : ℂ)‖/(|t| * ‖z‖) := by
    rw [hform,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_sub_rev]
  have hsmall : ‖z-(t : ℂ)‖≤(aperture+1)*z.im := by
    have h := Complex.norm_le_abs_re_add_abs_im (z-(t : ℂ))
    simp only [sub_re,ofReal_re,sub_im,ofReal_im,sub_zero,abs_of_pos hz.1] at h
    linarith [hz.2]
  have hnormBound : ‖z‖≤2*|t| := by
    have h := norm_le_norm_sub_add z (t : ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at h
    rw [dist_eq_norm] at hnear
    linarith
  have hA : |(kelvinCoordinate z).re-spectralDecompactification t|≤
      ((aperture+1)*z.im)/(|t| * ‖z‖) := by
    calc
      _≤‖kelvinCoordinate z-(spectralDecompactification t : ℂ)‖ := by
        simpa only [sub_re,ofReal_re] using Complex.abs_re_le_norm
          (kelvinCoordinate z-(spectralDecompactification t : ℂ))
      _=_ := hnorm
      _≤_ := div_le_div_of_nonneg_right hsmall (mul_nonneg htpos.le hnpos.le)
  have hprod := (le_div_iff₀ (mul_pos htpos hnpos)).mp hA
  have hquad : |(kelvinCoordinate z).re-spectralDecompactification t| * ‖z‖^2≤
      2*(aperture+1)*z.im := by
    have hh := mul_le_mul_of_nonneg_left hnormBound
      (mul_nonneg (abs_nonneg ((kelvinCoordinate z).re-spectralDecompactification t)) hnpos.le)
    nlinarith
  refine ⟨?_,?_⟩
  · rw [him]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hz.1) hspos
  · rw [him,neg_div,neg_neg,←mul_div_assoc,le_div_iff₀ hspos]
    exact hquad

theorem kelvin_lowerCone_mem_upper {t aperture : ℝ} (ht : t≠0) (ha : 0≤aperture)
    {z : ℂ} (hz : z∈lowerNontangentialCone t aperture) (hnear : dist z (t : ℂ)< |t|) :
    kelvinCoordinate z∈upperNontangentialCone (spectralDecompactification t) (2*(aperture+1)) := by
  have hc : conj z∈upperNontangentialCone t aperture := by
    constructor
    · simpa only [conj_im] using neg_pos.mpr hz.1
    · simpa only [conj_re,conj_im] using hz.2
  have hdist : dist (conj z) (t : ℂ)=dist z (t : ℂ) := by
    simpa only [Complex.conj_ofReal] using Complex.dist_conj_conj z (t : ℂ)
  have h := kelvin_upperCone_mem_lower ht ha hc (by rw [hdist];exact hnear)
  have hconj : kelvinCoordinate (conj z)=conj (kelvinCoordinate z) := by simp [kelvinCoordinate]
  rw [hconj] at h
  constructor
  · simpa only [conj_im,neg_lt_zero] using h.1
  · simpa only [conj_re,conj_im,neg_neg] using h.2

theorem kelvin_upperCone_tendsto_lower {t aperture : ℝ} (ht : t≠0) (ha : 0≤aperture) :
    Tendsto kelvinCoordinate (𝓝[upperNontangentialCone t aperture] (t : ℂ))
      (𝓝[lowerNontangentialCone (spectralDecompactification t) (2*(aperture+1))]
        (spectralDecompactification t : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : ContinuousAt kelvinCoordinate (t : ℂ) :=
      (continuousAt_id.inv₀ (Complex.ofReal_ne_zero.mpr ht)).sub continuousAt_const
    simpa only [kelvinCoordinate,spectralDecompactification,ofReal_sub,ofReal_inv,ofReal_one]
      using hc.tendsto.mono_left (show 𝓝[upperNontangentialCone t aperture] (t : ℂ)≤𝓝 (t : ℂ) from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (t : ℂ) (abs_pos.mpr ht))]
      with z hz hn
    exact kelvin_upperCone_mem_lower ht ha hz hn

theorem kelvin_lowerCone_tendsto_upper {t aperture : ℝ} (ht : t≠0) (ha : 0≤aperture) :
    Tendsto kelvinCoordinate (𝓝[lowerNontangentialCone t aperture] (t : ℂ))
      (𝓝[upperNontangentialCone (spectralDecompactification t) (2*(aperture+1))]
        (spectralDecompactification t : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : ContinuousAt kelvinCoordinate (t : ℂ) :=
      (continuousAt_id.inv₀ (Complex.ofReal_ne_zero.mpr ht)).sub continuousAt_const
    simpa only [kelvinCoordinate,spectralDecompactification,ofReal_sub,ofReal_inv,ofReal_one]
      using hc.tendsto.mono_left (show 𝓝[lowerNontangentialCone t aperture] (t : ℂ)≤𝓝 (t : ℂ) from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (t : ℂ) (abs_pos.mpr ht))]
      with z hz hn
    exact kelvin_lowerCone_mem_upper ht ha hz hn

#print axioms kelvin_upperCone_mem_lower
#print axioms kelvin_lowerCone_mem_upper
#print axioms kelvin_upperCone_tendsto_lower
#print axioms kelvin_lowerCone_tendsto_upper

end Cantor.InverseSpectral.InfiniteAbel
