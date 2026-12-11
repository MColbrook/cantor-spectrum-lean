module

public import Cantor.InverseSpectral.InfiniteAbel.EvaluationBoundary.Algebra
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # Actual L1 evaluation traces from the genuine L2 kernel classes

Holder's inequality applies to the actual harmonic measure. The exact
with-density identity then gives Lebesgue L1 traces and the literal
jump integral as a real inner pairing. No L1 pairing hypothesis or
zero-moment condition is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Set TauCeti
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal ComplexConjugate

theorem evaluation_pairing_integrable {mu : Measure ℝ} {w : ℝ→ℝ}
    (hwM : Measurable w) (hw0 : ∀t,0≤w t)
    (hrepr : volume.withDensity (fun t=>ENNReal.ofReal (w t))=mu)
    (cTheta cPsi : ℂ) {fTheta fPsi : ℝ→ℂ}
    (hfTheta : MemLp fTheta 2 mu) (hfPsi : MemLp fPsi 2 mu) :
    Integrable (evaluationPairingPlus cTheta cPsi w fTheta fPsi) volume ∧
      Integrable (evaluationPairingMinus cTheta cPsi w fTheta fPsi) volume := by
  have hh : MemLp (fun t=>fPsi t/cPsi-fTheta t/cTheta) 2 mu := by
    have heq : ((fun t=>fPsi t*cPsi⁻¹)-(fun t=>fTheta t*cTheta⁻¹))=ᵐ[mu]
        (fun t=>fPsi t/cPsi-fTheta t/cTheta) :=
      Eventually.of_forall (fun t=>by simp only [Pi.sub_apply,div_eq_mul_inv])
    exact MemLp.ae_eq heq ((hfPsi.mul_const cPsi⁻¹).sub (hfTheta.mul_const cTheta⁻¹))
  have hprod : Integrable (fun t=>(fPsi t/cPsi-fTheta t/cTheta)*conj (fTheta t)) mu :=
    hh.integrable_mul hfTheta.star
  rw [←hrepr,TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    hwM.aemeasurable (Eventually.of_forall hw0)] at hprod
  have hp : Integrable (evaluationPairingPlus cTheta cPsi w fTheta fPsi) volume := by
    apply (hprod.const_mul (I*(Real.pi:ℂ))).congr
    exact Eventually.of_forall (fun t=>by
      simp only [evaluationPairingPlus,Complex.real_smul,ofReal_mul,mul_assoc])
  refine ⟨hp,?_⟩
  have hm : Integrable (fun t=>conj (evaluationPairingPlus cTheta cPsi w fTheta fPsi t)) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hp
  exact hm.congr (Eventually.of_forall (fun t=>(evaluationPairingMinus_eq_conj cTheta cPsi w fTheta fPsi t).symm))

theorem integral_evaluationPairingPlus {K : Set ℝ} {mu : Measure ℝ} {w : ℝ→ℝ}
    (hwM : Measurable w) (hw0 : ∀t,0≤w t) (hwK : ∀t∉K,w t=0)
    (hrepr : volume.withDensity (fun t=>ENNReal.ofReal (w t))=mu)
    (cTheta cPsi : ℂ) (fTheta fPsi : ℝ→ℂ) :
    (∫t in K,evaluationPairingPlus cTheta cPsi w fTheta fPsi t)=
      I*(Real.pi:ℂ)*(∫t,(fPsi t/cPsi-fTheta t/cTheta)*conj (fTheta t)∂mu) := by
  calc
    _ = ∫t,evaluationPairingPlus cTheta cPsi w fTheta fPsi t :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun t ht=>by simp only [evaluationPairingPlus,hwK t ht,mul_zero,ofReal_zero,zero_mul])
    _ = I*(Real.pi:ℂ)*(∫t,w t • ((fPsi t/cPsi-fTheta t/cTheta)*conj (fTheta t))) := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun t=>by
        simp only [evaluationPairingPlus,Complex.real_smul,ofReal_mul,mul_assoc])
    _ = _ := by
      rw [←hrepr,TauCeti.MeasureTheory.integral_withDensity_ofReal
        hwM.aemeasurable (Eventually.of_forall hw0)]

theorem integral_evaluation_pairing_jump {K : Set ℝ} {mu : Measure ℝ} {w : ℝ→ℝ}
    (hwM : Measurable w) (hw0 : ∀t,0≤w t) (hwK : ∀t∉K,w t=0)
    (hrepr : volume.withDensity (fun t=>ENNReal.ofReal (w t))=mu)
    (cTheta cPsi : ℂ) {fTheta fPsi : ℝ→ℂ}
    (hfTheta : MemLp fTheta 2 mu) (hfPsi : MemLp fPsi 2 mu) :
    (∫t in K,evaluationPairingPlus cTheta cPsi w fTheta fPsi t-
      evaluationPairingMinus cTheta cPsi w fTheta fPsi t)=
      I*((2*Real.pi:ℝ):ℂ)*
        (((∫t,(fPsi t/cPsi-fTheta t/cTheta)*conj (fTheta t)∂mu).re):ℂ) := by
  obtain ⟨hp,hm⟩ := evaluation_pairing_integrable hwM hw0 hrepr cTheta cPsi hfTheta hfPsi
  rw [integral_sub hp.integrableOn hm.integrableOn]
  simp_rw [evaluationPairingMinus_eq_conj]
  rw [integral_conj,integral_evaluationPairingPlus hwM hw0 hwK hrepr]
  generalize (∫t,(fPsi t/cPsi-fTheta t/cTheta)*conj (fTheta t)∂mu)=J
  apply Complex.ext <;>
    simp only [sub_re,sub_im,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,conj_re,conj_im] <;> ring

#print axioms evaluation_pairing_integrable
#print axioms integral_evaluationPairingPlus
#print axioms integral_evaluation_pairing_jump

end Cantor.InverseSpectral.InfiniteAbel
