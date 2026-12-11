module

public import Cantor.ThinSpectrum.IDS.Phase

/-! # The exact phase-density/conjugacy estimate

At an elliptic energy, the nonnegative phase density is the absolute
derivative of arccos(Delta/2), divided by pi times the period. Its lower
bound is proved from the actual Schrödinger flow and energy identity.
Identification with a globally unwrapped IDS is not asserted here.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum.IDS

open TauCeti MeasureTheory Set

def phaseDensity (V : ℝ → ℝ) (T E : ℝ) : ℝ :=
  |deriv (floquetPhase V T) E| /(Real.pi*T)

theorem phaseDensity_conjugacy_lower {V : ℝ → ℝ} {E T R Q : ℝ}
    {w : ℝ → ℂ} {rho : ℂ} (hV : Continuous V)
    (hw : IsHillSolution (fun x => -V x) (E:ℂ) w)
    (hfloquet : ∀ x, w (x+T)=rho*w x) (hrho : rho.re^2+rho.im^2=1)
    (hW : 0 < (hillSolutionPair hw).wronskian 0) (hT : 0 < T)
    (helliptic : |discriminant V T E| < 2) (hE : |E| ≤ R)
    (hVbound : ∀ x ∈ Icc 0 T, |V x| ≤ Q) :
    (∫ x in 0..T, hsNorm ((hillSolutionPair hw).conjugacy x)^2)/
      (2*Real.pi*T*(1+R+Q)) ≤ phaseDensity V T E := by
  have hR : 0 ≤ R := (abs_nonneg E).trans hE
  have hQ : 0 ≤ Q := (abs_nonneg (V 0)).trans (hVbound 0 ⟨le_rfl,hT.le⟩)
  have hC : 0 < 1+R+Q := by linarith
  have hpiT : 0 < Real.pi*T := mul_pos Real.pi_pos hT
  have hden : 0 < 2*Real.pi*T*(1+R+Q) := by positivity
  have habs := abs_deriv_floquetPhase hV hw hfloquet hrho hW hT.le helliptic
  have henergy := hill_floquet_integral_conjugacy_le hV hw hfloquet hrho hW hT.le hE hVbound
  have hid : (1+R+Q)*(∫ x in 0..T, ‖w x‖^2)/(hillSolutionPair hw).wronskian 0=
      2*(1+R+Q)*|deriv (floquetPhase V T) E| := by
    rw [habs]
    ring
  rw [hid] at henergy
  apply (div_le_div_iff₀ hden hpiT).mpr
  nlinarith [mul_le_mul_of_nonneg_right henergy hpiT.le]

#print axioms phaseDensity_conjugacy_lower

end Cantor.ThinSpectrum.IDS
