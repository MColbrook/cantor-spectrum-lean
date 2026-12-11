module

public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.QuadraticSlices
public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Boundary.Basic

/-! # The genuine Hardy-p bound for a Cauchy transform of an L1 intersection Lp density

This applies Tau Ceti's Mihlin-Hormander/Riesz Lp bound to the quadratic
Poisson smoothing, whose square integrability has already been proved
without any L2 assumption on the density. The canonical all-p Hardy
boundary theorem is consequently applicable for every 1<p<infinity.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy.CauchyTransform

open Complex Filter MeasureTheory Set TauCeti UpperHalfPlane
open scoped FourierTransform Real ENNReal Convolution Topology

theorem exists_uniform_eLpNorm_densityCauchyIntegral_slice_le {p : ℝ≥0∞}
    (hp : 1<p) (hpt : p≠∞) :
    ∃C : ℝ≥0∞,C<∞ ∧∀(w : ℝ → ℝ),Integrable w volume →
      ∀(y : ℝ),0<y →
        eLpNorm (fun x : ℝ => densityCauchyIntegral w ((x:ℂ)+y*I)) p volume≤
          C*eLpNorm (fun t : ℝ => (w t:ℂ)) p volume := by
  obtain ⟨C,hC⟩ := exists_eLpNorm_rieszTransform_le (E:=ℝ) (F:=ℂ) hp hpt
  refine ⟨‖-(Real.pi:ℂ)‖ₑ*C+‖I*Real.pi‖ₑ,by finiteness,?_⟩
  intro w hw y hy
  let a := quadraticPoissonSlice w hy
  have hhilbert : eLpNorm (rieszTransform ℂ (1:ℝ) a) p volume≤
      C*eLpNorm a p volume := by
    simpa only [nnnorm_one,ENNReal.coe_one,mul_one] using hC (1:ℝ) a
  rw [eLpNorm_congr_ae (densityCauchyIntegral_slice_ae_quadratic hw hy)]
  change eLpNorm ((-(Real.pi:ℂ)) • (fun x => (rieszTransform ℂ (1:ℝ) a) x)+
      (I*Real.pi) • (fun x => a x)) p volume≤_
  calc
    _≤eLpNorm ((-(Real.pi:ℂ)) • (fun x => (rieszTransform ℂ (1:ℝ) a) x)) p volume+
        eLpNorm ((I*Real.pi) • (fun x => a x)) p volume := eLpNorm_add_le hp.le
    _=‖-(Real.pi:ℂ)‖ₑ*eLpNorm (rieszTransform ℂ (1:ℝ) a) p volume+
        ‖I*Real.pi‖ₑ*eLpNorm a p volume := by rw [eLpNorm_const_smul,eLpNorm_const_smul]
    _≤‖-(Real.pi:ℂ)‖ₑ*(C*eLpNorm a p volume)+
        ‖I*Real.pi‖ₑ*eLpNorm a p volume := by gcongr
    _=(‖-(Real.pi:ℂ)‖ₑ*C+‖I*Real.pi‖ₑ)*eLpNorm a p volume := by ring
    _≤_ := mul_le_mul le_rfl (eLpNorm_quadraticPoissonSlice_le hw hp.le hy) zero_le zero_le

theorem densityCauchyIntegral_memUpperHalfPlaneHardy {w : ℝ → ℝ}
    (hw : Integrable w volume) {p : ℝ≥0∞} (hp : 1<p) (hpt : p≠∞)
    (hwp : MemLp (fun t : ℝ => (w t:ℂ)) p volume) :
    MemUpperHalfPlaneHardy p (densityCauchyIntegral w) := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_eLpNorm_densityCauchyIntegral_slice_le hp hpt
  apply MemUpperHalfPlaneHardy.of_eLpNorm_le
    (C:=C*eLpNorm (fun t : ℝ => (w t:ℂ)) p volume)
  · exact (differentiableOn_L1_cauchy_integral hw.ofReal).mono
      (fun z hz => ne_of_gt hz)
  · exact ENNReal.mul_lt_top hC hwp.eLpNorm_lt_top
  · exact hbound w hw

#print axioms exists_uniform_eLpNorm_densityCauchyIntegral_slice_le
#print axioms densityCauchyIntegral_memUpperHalfPlaneHardy

end Cantor.InverseSpectral.DirectCauchy.CauchyTransform
