module

public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.CauchySlices

/-! # Quadratic representation of Cauchy slices for an L1 real density

The smoothing is square integrable because the Poisson kernel is in L2 and
the density is in L1. No square-integrability condition on the density is
used. This is the precise interface at which the genuine canonical Riesz
Lp estimate can be applied.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy.CauchyTransform

open Complex Filter MeasureTheory Set TauCeti ContinuousLinearMap
open scoped FourierTransform Real ENNReal Convolution

def quadraticPoissonSlice (w : ℝ → ℝ) {y : ℝ} (hy : 0<y) : Lp ℂ 2 (volume:Measure ℝ) :=
  convolutionLp ENNReal.ofNat_ne_top w volume
    ((memLp_upperHalfPlanePoissonKernel_ofReal
      (z:=(y:ℂ)*I) (by simpa using hy) (q:=2) (by norm_num)).toLp _)

theorem quadraticPoissonSlice_ae {w : ℝ → ℝ} (hw : Integrable w volume)
    {y : ℝ} (hy : 0<y) :
    ⇑(quadraticPoissonSlice w hy)=ᵐ[volume]
      (fun x : ℝ => upperHalfPlanePoissonIntegralFun (fun t => (w t:ℂ)) ((x:ℂ)+y*I)) := by
  exact (convolutionLp_ae_eq_convolution ENNReal.ofNat_ne_top hw
    (memLp_upperHalfPlanePoissonKernel_ofReal
      (z:=(y:ℂ)*I) (by simpa using hy) (q:=2) (by norm_num))).trans
    (.of_forall fun x => convolution_density_poisson_eq w y x)

theorem hilbert_quadraticPoissonSlice_ae {w : ℝ → ℝ} (hw : Integrable w volume)
    {y : ℝ} (hy : 0<y) :
    ⇑(rieszTransform ℂ (1:ℝ) (quadraticPoissonSlice w hy))=ᵐ[volume]
      (w ⋆[lsmul ℝ ℝ,volume] conjugatePoissonKernel y) := by
  unfold quadraticPoissonSlice
  rw [hilbert_convolutionLp hw,hilbert_poissonKernel hy]
  exact convolutionLp_ae_eq_convolution ENNReal.ofNat_ne_top hw
    (memLp_conjugatePoissonKernel hy)

theorem densityCauchyIntegral_slice_ae_quadratic {w : ℝ → ℝ} (hw : Integrable w volume)
    {y : ℝ} (hy : 0<y) :
    (fun x : ℝ => densityCauchyIntegral w ((x:ℂ)+y*I))=ᵐ[volume]
      (fun x => -(Real.pi:ℂ)*(rieszTransform ℂ (1:ℝ) (quadraticPoissonSlice w hy)) x+
        (I*Real.pi)*(quadraticPoissonSlice w hy) x) := by
  filter_upwards [quadraticPoissonSlice_ae hw hy,
    hilbert_quadraticPoissonSlice_ae hw hy] with x hp hq
  rw [hp,hq,densityCauchyIntegral_slice hw hy]

theorem eLpNorm_quadraticPoissonSlice_le {w : ℝ → ℝ} (hw : Integrable w volume)
    {p : ℝ≥0∞} (hp : 1≤p) {y : ℝ} (hy : 0<y) :
    eLpNorm (quadraticPoissonSlice w hy) p volume≤
      eLpNorm (fun t : ℝ => (w t:ℂ)) p volume := by
  rw [eLpNorm_congr_ae (quadraticPoissonSlice_ae hw hy)]
  exact eLpNorm_upperHalfPlanePoissonIntegralFun_add_mul_I_le hw.ofReal.aestronglyMeasurable hp hy

#print axioms quadraticPoissonSlice_ae
#print axioms hilbert_quadraticPoissonSlice_ae
#print axioms densityCauchyIntegral_slice_ae_quadratic
#print axioms eLpNorm_quadraticPoissonSlice_le

end Cantor.InverseSpectral.DirectCauchy.CauchyTransform
