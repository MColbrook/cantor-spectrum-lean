module

public import Cantor.ThinSpectrum.IDS.TraceVariation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Exact derivative of the actual Floquet phase

The phase is literally arccos of half the actual discriminant. Its derivative
is derived from the genuine Schrödinger flow, including the factor 2 and the
positive Wronskian normalization used in the paper.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum.IDS

open TauCeti MeasureTheory Matrix

def floquetPhase (V : ℝ → ℝ) (T E : ℝ) : ℝ :=
  Real.arccos (discriminant V T E/2)

theorem discriminant_eq_twice_floquet_real {V : ℝ → ℝ} {E T : ℝ}
    {w : ℝ → ℂ} {rho : ℂ} (hV : Continuous V)
    (hw : IsHillSolution (fun x => -V x) (E:ℂ) w)
    (hfloquet : ∀ x, w (x+T)=rho*w x) (hrho : rho.re^2+rho.im^2=1)
    (hW : 0 < (hillSolutionPair hw).wronskian 0) :
    discriminant V T E=2*rho.re := by
  let C := (hillSolutionPair hw).conjugacy 0
  have hC : IsUnit C.det := by
    rw [RealSchrodingerPair.det_conjugacy _ hW]
    exact isUnit_one
  have hmon := hill_actual_period_monodromy_eq_conjugacy hV hw hfloquet hrho hW 0
  simp only [realTransfer,zero_add,realFundamental_zero hV,inv_one,mul_one] at hmon
  have htrace : trace ((C⁻¹*rotation rho.re (-rho.im))*C)=trace (rotation rho.re (-rho.im)) := by
    rw [trace_mul_comm,← mul_assoc,Matrix.mul_nonsing_inv _ hC,one_mul]
  calc
    discriminant V T E=trace (realFundamental V E T) := (trace_fin_two _).symm
    _ = trace ((C⁻¹*rotation rho.re (-rho.im))*C) := congrArg trace hmon
    _ = trace (rotation rho.re (-rho.im)) := htrace
    _ = 2*rho.re := by simp [trace_fin_two,rotation]; ring

theorem abs_deriv_floquetPhase {V : ℝ → ℝ} {E T : ℝ}
    {w : ℝ → ℂ} {rho : ℂ} (hV : Continuous V)
    (hw : IsHillSolution (fun x => -V x) (E:ℂ) w)
    (hfloquet : ∀ x, w (x+T)=rho*w x) (hrho : rho.re^2+rho.im^2=1)
    (hW : 0 < (hillSolutionPair hw).wronskian 0) (hT : 0 ≤ T)
    (helliptic : |discriminant V T E| < 2) :
    |deriv (floquetPhase V T) E|=
      (∫ t in 0..T, ‖w t‖^2)/(2*(hillSolutionPair hw).wronskian 0) := by
  let W := (hillSolutionPair hw).wronskian 0
  let m := ∫ t in 0..T, ‖w t‖^2
  let d := deriv (discriminant V T) E
  have htr := discriminant_eq_twice_floquet_real hV hw hfloquet hrho hW
  have ha : |rho.re| < 1 := by
    rw [htr,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))] at helliptic
    linarith
  have hb : rho.im ≠ 0 := by
    intro hb
    rw [hb] at hrho
    have hlt := abs_lt.mp ha
    nlinarith
  have hsqrt : Real.sqrt (1-(discriminant V T E/2)^2)=|rho.im| := by
    have hid : 1-(discriminant V T E/2)^2=rho.im^2 := by rw [htr]; nlinarith [hrho]
    rw [hid,Real.sqrt_sq_eq_abs]
  have hmass : 0 ≤ m := intervalIntegral.integral_nonneg hT (fun t ht => sq_nonneg ‖w t‖)
  have hvar : W*d=-rho.im*m := wronskian_mul_deriv_discriminant hV hw hfloquet hrho
  have habs : W*|d|=|rho.im| *m := by
    have h := congrArg abs hvar
    simpa only [abs_mul,abs_neg,abs_of_pos (show 0 < W from hW),abs_of_nonneg hmass] using h
  have h1 : discriminant V T E/2 ≠ -1 := by rw [htr]; nlinarith [abs_lt.mp ha]
  have h2 : discriminant V T E/2 ≠ 1 := by rw [htr]; nlinarith [abs_lt.mp ha]
  have hd := (Real.hasDerivAt_arccos h1 h2).comp E ((hasDerivAt_discriminant hV E T).div_const 2)
  have hdtrace : operatorTrace (deriv (fun e => firstOrderFlow V e T) E)=d :=
    (hasDerivAt_discriminant hV E T).deriv.symm
  have hderiv : deriv (floquetPhase V T) E=-(1/|rho.im|)*(d/2) := by
    change deriv (fun e => Real.arccos (discriminant V T e/2)) E=-(1/|rho.im|)*(d/2)
    simpa only [Function.comp_def,hsqrt,hdtrace] using hd.deriv
  rw [hderiv,abs_mul,abs_neg,abs_div,abs_one,abs_abs,abs_div,
    abs_of_pos (by norm_num : 0 < (2:ℝ))]
  change 1/|rho.im| *(|d| /2)=m/(2*W)
  have hWne : W≠0 := hW.ne'
  have hbne : |rho.im|≠0 := abs_ne_zero.mpr hb
  field_simp [hWne,hbne]; nlinarith [habs]

#print axioms discriminant_eq_twice_floquet_real
#print axioms abs_deriv_floquetPhase

end Cantor.ThinSpectrum.IDS
