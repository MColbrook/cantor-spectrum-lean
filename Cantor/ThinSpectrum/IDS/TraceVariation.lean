module

public import Cantor.ThinSpectrum.IDS.TraceAlgebra

/-! # The energy derivative of the actual Hill discriminant

The Floquet initial frame is fixed at the energy in question. Dyson's
parameter derivative and preserved Wronskian give the exact mass formula.
No differentiable choice of Floquet eigenvectors is assumed.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum.IDS

open TauCeti MeasureTheory

def discriminant (V : ℝ → ℝ) (T E : ℝ) : ℝ :=
  (realFundamental V E T) 0 0+(realFundamental V E T) 1 1

theorem operatorTrace_firstOrderFlow {V : ℝ → ℝ} (hV : Continuous V) (E T : ℝ) :
    operatorTrace (firstOrderFlow V E T)=discriminant V T E := by
  simp [operatorTrace,firstOrderFlow_apply hV,discriminant]

theorem hasDerivAt_discriminant {V : ℝ → ℝ} (hV : Continuous V) (E T : ℝ) :
    HasDerivAt (discriminant V T)
      (operatorTrace (deriv (fun e => firstOrderFlow V e T) E)) E := by
  have hD := (differentiableAt_firstOrderFlow_energy hV E T).hasDerivAt
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt E
    (hD.clm_apply (hasDerivAt_const E ((1:ℝ),0)))
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt E
    (hD.clm_apply (hasDerivAt_const E ((0:ℝ),1)))
  have h : HasDerivAt (fun e => operatorTrace (firstOrderFlow V e T))
      (operatorTrace (deriv (fun e => firstOrderFlow V e T) E)) E := by
    simpa [operatorTrace,Function.comp_def] using! h1.add h2
  simpa only [operatorTrace_firstOrderFlow hV] using h

theorem wronskian_mul_deriv_discriminant {V : ℝ → ℝ} {E T : ℝ}
    {w : ℝ → ℂ} {rho : ℂ} (hV : Continuous V)
    (hw : IsHillSolution (fun x => -V x) (E:ℂ) w)
    (hfloquet : ∀ x, w (x+T)=rho*w x) (hrho : rho.re^2+rho.im^2=1) :
    (hillSolutionPair hw).wronskian 0 * deriv (discriminant V T) E=
      -rho.im*(∫ t in 0..T, ‖w t‖^2) := by
  let p : PhaseSpace := ((w 0).re,(deriv w 0).re)
  let q : PhaseSpace := ((w 0).im,(deriv w 0).im)
  let D := deriv (fun e => firstOrderFlow V e T) E
  have hp (t : ℝ) : firstOrderFlow V E t p=((w t).re,(deriv w t).re) :=
    (hill_re_eq_flow hV hw t).symm
  have hq (t : ℝ) : firstOrderFlow V E t q=((w t).im,(deriv w t).im) :=
    (hill_im_eq_flow hV hw t).symm
  have h0 : w T=rho*w 0 := by simpa using hfloquet 0
  have hd0 : deriv w T=rho*deriv w 0 := by
    simpa using hill_deriv_floquet hw hfloquet 0
  have hUp : firstOrderFlow V E T p=rho.re • p-rho.im • q := by
    rw [hp]
    ext <;> simp [p,q,h0,hd0,Complex.mul_re,smul_eq_mul]
  have hUq : firstOrderFlow V E T q=rho.im • p+rho.re • q := by
    rw [hq]
    ext <;> simp [p,q,h0,hd0,Complex.mul_im,smul_eq_mul,add_comm]
  have hpp := wronskian_energy_variation hV E T p p
  have hqq := wronskian_energy_variation hV E T q q
  have hpq := wronskian_energy_variation hV E T p q
  have hqp := wronskian_energy_variation hV E T q p
  have hcross : wronskianForm (rho.re • p-rho.im • q) (D q)=
      wronskianForm (rho.im • p+rho.re • q) (D p) := by
    rw [← hUp,← hUq]
    exact hpq.trans (by simpa only [mul_comm] using hqp.symm)
  have htrace := rotation_trace_variation D p q rho.re rho.im hrho hcross
  rw [← hUp,← hUq] at htrace
  have hmass : wronskianForm (firstOrderFlow V E T p) (D p)+
      wronskianForm (firstOrderFlow V E T q) (D q)=
        -(∫ t in 0..T, ‖w t‖^2) := by
    rw [hpp,hqq,← neg_add,← intervalIntegral.integral_add]
    · congr 1
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [hp,hq,Complex.sq_norm,Complex.normSq_apply]
    · simpa only [hp,hillSolutionPair,Pi.mul_apply] using!
        (((hillSolutionPair hw).continuous_u).mul ((hillSolutionPair hw).continuous_u)).intervalIntegrable 0 T
    · simpa only [hq,hillSolutionPair,Pi.mul_apply] using!
        (((hillSolutionPair hw).continuous_v).mul ((hillSolutionPair hw).continuous_v)).intervalIntegrable 0 T
  rw [hmass] at htrace
  rw [(hasDerivAt_discriminant hV E T).deriv]
  simpa only [wronskianForm_apply,p,q,hillSolutionPair,RealSchrodingerPair.wronskian,
    mul_neg,neg_mul] using htrace

#print axioms hasDerivAt_discriminant
#print axioms wronskian_mul_deriv_discriminant

end Cantor.ThinSpectrum.IDS
