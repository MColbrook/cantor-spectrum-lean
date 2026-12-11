module

public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.ConjugatePoisson
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic

/-! # The genuine Hilbert transform of the Poisson kernel

All operators here are the canonical quadratic Riesz transform and quadratic
Bochner convolution. We reuse Tau Ceti's actual Fourier multiplier, Plancherel,
and convolution theorems; no boundary or Hilbert-transform identity is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy.CauchyTransform

open Complex Filter MeasureTheory Set TauCeti
open scoped FourierTransform Real ENNReal Convolution

theorem rieszSymbol_one_real (xi : ℝ) :
    rieszSymbol (1:ℝ) xi= -I*(Real.sign xi:ℂ) := by
  simpa only [one_mul] using rieszSymbol_real (1:ℝ) xi

theorem coeFn_fourier_hilbert (f : Lp ℂ 2 (volume:Measure ℝ)) :
    ⇑(𝓕 (rieszTransform ℂ (1:ℝ) f):Lp ℂ 2 volume)=ᵐ[volume]
      (fun xi => rieszSymbol (1:ℝ) xi*(𝓕 f:Lp ℂ 2 volume) xi) := by
  rw [fourier_rieszTransform]
  filter_upwards [Lp.coeFn_lpSMul (r:=2) (rieszSymbolLp (1:ℝ)) (𝓕 f),
    coeFn_rieszSymbolLp (1:ℝ)] with xi hmul hsymbol
  simp only [hmul,hsymbol,Pi.smul_apply',smul_eq_mul]

theorem hilbert_poissonKernel {y : ℝ} (hy : 0<y) :
    rieszTransform ℂ (1:ℝ)
      ((memLp_upperHalfPlanePoissonKernel_ofReal
        (z:=(y:ℂ)*I) (by simpa using hy) (q:=2) (by norm_num)).toLp _)=
      (memLp_conjugatePoissonKernel hy).toLp _ := by
  apply Lp.ext_fourier
  filter_upwards [coeFn_fourier_hilbert
    ((memLp_upperHalfPlanePoissonKernel_ofReal
      (z:=(y:ℂ)*I) (by simpa using hy) (q:=2) (by norm_num)).toLp _),
    (isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel ((y:ℂ)*I)).ofReal.coeFn_fourier_toLp
      (memLp_upperHalfPlanePoissonKernel_ofReal
        (z:=(y:ℂ)*I) (by simpa using hy) (q:=2) (by norm_num)),
    fourier_conjugatePoissonKernel hy] with xi hleft hp hright
  rw [hleft,hp,hright,fourier_upperHalfPlanePoissonKernel_mul_I hy,
    rieszSymbol_one_real]
  simp only [conjugatePoissonSymbol,Pi.smul_apply,smul_eq_mul,signedExponential]
  ring

theorem hilbert_convolutionLp {w : ℝ → ℝ} (hw : Integrable w volume)
    (f : Lp ℂ 2 (volume:Measure ℝ)) :
    rieszTransform ℂ (1:ℝ) (convolutionLp ENNReal.ofNat_ne_top w volume f)=
      convolutionLp ENNReal.ofNat_ne_top w volume (rieszTransform ℂ (1:ℝ) f) := by
  apply Lp.ext_fourier
  filter_upwards [coeFn_fourier_hilbert (convolutionLp ENNReal.ofNat_ne_top w volume f),
    coeFn_fourier_convolutionLp hw f,
    coeFn_fourier_convolutionLp hw (rieszTransform ℂ (1:ℝ) f),
    coeFn_fourier_hilbert f] with xi hleft hconv hright hhilbert
  rw [hleft,hconv,hright,hhilbert]
  simp only [smul_eq_mul]
  ring

#print axioms rieszSymbol_one_real
#print axioms coeFn_fourier_hilbert
#print axioms hilbert_poissonKernel
#print axioms hilbert_convolutionLp

end Cantor.InverseSpectral.DirectCauchy.CauchyTransform
