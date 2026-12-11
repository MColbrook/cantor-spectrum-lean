module

public import Cantor.ThinSpectrum.FloquetConjugacy
public import TauCeti.Analysis.ODE.Hill.Floquet
public import TauCeti.Analysis.Calculus.PeriodicDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Genuine Hill solutions supply the classical Floquet energy bounds

This uses the canonical TauCeti Hill equation, not an abstract transfer oracle.
Its potential convention is `w''+(lambda+Q)w=0`; hence `Q=-V` and `lambda=E`
give the manuscript's actual Schrödinger equation `-w''+Vw=Ew`.

TauCeti Hill/Floquet is reused with attribution to the Tau Ceti contributors
and its stated lean-DLMF source (Apache-2.0). This module is checked only in
the separately pinned canonical Lean 4.37.0-rc1 environment.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set MeasureTheory

def hillSolutionPair {V : ℝ → ℝ} {E : ℝ} {w : ℝ → ℂ}
    (hw : TauCeti.IsHillSolution (fun x => -V x) (E:ℂ) w) : RealSchrodingerPair V E where
  u x := (w x).re
  v x := (w x).im
  du x := (deriv w x).re
  dv x := (deriv w x).im
  deriv_u x := by
    simpa [Function.comp_def] using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hw.hasDerivAt x)
  deriv_v x := by
    simpa [Function.comp_def] using! Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hw.hasDerivAt x)
  deriv_du x := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hw.hasDerivAt_deriv x)
    simpa [Function.comp_def,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using! h
  deriv_dv x := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hw.hasDerivAt_deriv x)
    simpa [Function.comp_def,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using! h

theorem hillSolutionPair_mass {V : ℝ → ℝ} {E : ℝ} {w : ℝ → ℂ}
    (hw : TauCeti.IsHillSolution (fun x => -V x) (E:ℂ) w) (x : ℝ) :
    (hillSolutionPair hw).mass x=‖w x‖^2 := by
  change (w x).re^2+(w x).im^2=‖w x‖^2
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem hillSolutionPair_energy {V : ℝ → ℝ} {E : ℝ} {w : ℝ → ℂ}
    (hw : TauCeti.IsHillSolution (fun x => -V x) (E:ℂ) w) (x : ℝ) :
    (hillSolutionPair hw).energy x=‖deriv w x‖^2 := by
  change (deriv w x).re^2+(deriv w x).im^2=‖deriv w x‖^2
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

/-- Differentiating the actual Floquet relation supplies the derivative
boundary relation, rather than assuming it independently. -/
theorem hill_deriv_floquet {V : ℝ → ℝ} {E T : ℝ} {w : ℝ → ℂ} {rho : ℂ}
    (_hw : TauCeti.IsHillSolution (fun x => -V x) (E:ℂ) w)
    (hfloquet : ∀ x, w (x+T)=rho*w x) (x : ℝ) :
    deriv w (x+T)=rho*deriv w x := by
  exact Function.deriv_add_eq_mul_of_forall_add_eq_mul hfloquet x

/-- The actual canonical Hill solution with a unit Floquet multiplier obeys
the explicit period-integral bound for the normalized conjugacy. -/
theorem hill_floquet_integral_conjugacy_le {V : ℝ → ℝ} {E T R Q : ℝ}
    {w : ℝ → ℂ} {rho : ℂ} (hV : Continuous V)
    (hw : TauCeti.IsHillSolution (fun x => -V x) (E:ℂ) w)
    (hfloquet : ∀ x, w (x+T)=rho*w x) (hrho : rho.re^2+rho.im^2=1)
    (hW : 0 < (hillSolutionPair hw).wronskian 0)
    (hT : 0 ≤ T) (hE : |E| ≤ R) (hVbound : ∀ x ∈ Icc 0 T, |V x| ≤ Q) :
    (∫ x in 0..T, (hsNorm ((hillSolutionPair hw).conjugacy x))^2) ≤
      (1+R+Q)*(∫ x in 0..T, ‖w x‖^2)/(hillSolutionPair hw).wronskian 0 := by
  have h0 : w T=rho*w 0 := by simpa using hfloquet 0
  have hd0 : deriv w T=rho*deriv w 0 := by
    simpa using hill_deriv_floquet hw hfloquet 0
  have hu := congrArg Complex.re h0
  have hv := congrArg Complex.im h0
  have hdu := congrArg Complex.re hd0
  have hdv := congrArg Complex.im hd0
  have h := (hillSolutionPair hw).integral_hsNorm_conjugacy_sq_le hV hW hT hE hVbound hrho
    (by simpa [hillSolutionPair,Complex.mul_re] using hu)
    (by simpa [hillSolutionPair,Complex.mul_im,add_comm] using hv)
    (by simpa [hillSolutionPair,Complex.mul_re] using hdu)
    (by simpa [hillSolutionPair,Complex.mul_im,add_comm] using hdv)
  simpa only [hillSolutionPair_mass] using h

#print axioms hillSolutionPair
#print axioms hill_deriv_floquet
#print axioms hill_floquet_integral_conjugacy_le

end Cantor.ThinSpectrum
