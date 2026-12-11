module

public import Cantor.InverseSpectral.InfiniteAbel.KelvinCone
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-! # Exact reciprocal transport of full half-plane approach filters -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set TauCeti UpperHalfPlane
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology

theorem kelvin_upper_slit_tendsto_lower {t : ℝ} (ht : t≠0) :
    Tendsto kelvinCoordinate (𝓝[upperHalfPlaneSet] (t : ℂ))
      (𝓝[{z : ℂ|z.im<0}] (spectralDecompactification t : ℂ)) := by
  have htC : (t : ℂ)≠0 := ofReal_ne_zero.mpr ht
  have hT : ContinuousAt kelvinCoordinate (t : ℂ) := (continuousAt_id.inv₀ htC).sub continuousAt_const
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · convert hT.tendsto.mono_left nhdsWithin_le_nhds using 1
    simp only [kelvinCoordinate,spectralDecompactification,ofReal_sub,ofReal_inv,ofReal_one]
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z≠0 := fun h=>by rw [h,zero_im] at hz;exact lt_irrefl _ hz
    change (kelvinCoordinate z).im<0
    simp only [kelvinCoordinate,sub_im,one_im,sub_zero,inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hz) (Complex.normSq_pos.mpr hz0)

theorem kelvin_lower_slit_tendsto_upper {t : ℝ} (ht : t≠0) :
    Tendsto kelvinCoordinate (𝓝[{z : ℂ|z.im<0}] (t : ℂ))
      (𝓝[upperHalfPlaneSet] (spectralDecompactification t : ℂ)) := by
  have htC : (t : ℂ)≠0 := ofReal_ne_zero.mpr ht
  have hT : ContinuousAt kelvinCoordinate (t : ℂ) := (continuousAt_id.inv₀ htC).sub continuousAt_const
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · convert hT.tendsto.mono_left nhdsWithin_le_nhds using 1
    simp only [kelvinCoordinate,spectralDecompactification,ofReal_sub,ofReal_inv,ofReal_one]
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z≠0 := fun h=>by rw [h,zero_im] at hz;exact lt_irrefl _ hz
    change 0<(kelvinCoordinate z).im
    simp only [kelvinCoordinate,sub_im,one_im,sub_zero,inv_im]
    exact div_pos (neg_pos.mpr hz) (Complex.normSq_pos.mpr hz0)

#print axioms kelvin_upper_slit_tendsto_lower
#print axioms kelvin_lower_slit_tendsto_upper

end Cantor.InverseSpectral.InfiniteAbel
