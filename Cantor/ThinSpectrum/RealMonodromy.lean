module

public import Cantor.ThinSpectrum.HillBridge
public import Cantor.ThinSpectrum.UniformHyperbolicity
public import Mathlib.Tactic.NoncommRing

/-!
# Actual real Schrödinger monodromy for arbitrary periods

The entries are the real canonical Hill fundamental solutions for Q=-V and
lambda=E. Their reality, unit Wronskian and period-shift identities are reused
from TauCeti. The monodromy is defined for every real period T, not just π.
The matrix-power growth conclusions therefore concern actual ODE transfer.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Matrix Set

def realFundamental (V : ℝ → ℝ) (E x : ℝ) : Matrix2 :=
  !![(TauCeti.hillWI (-V) (E:ℂ) x).re,
     (TauCeti.hillWII (-V) (E:ℂ) x).re;
     (deriv (TauCeti.hillWI (-V) (E:ℂ)) x).re,
     (deriv (TauCeti.hillWII (-V) (E:ℂ)) x).re]

theorem realFundamental_zero {V : ℝ → ℝ} (hV : Continuous V) (E : ℝ) :
    realFundamental V E 0=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realFundamental,TauCeti.hillWI_zero hV.neg,TauCeti.deriv_hillWII_zero hV.neg]

theorem det_realFundamental {V : ℝ → ℝ} (hV : Continuous V) (E x : ℝ) :
    (realFundamental V E x).det=1 := by
  have h := congrArg Complex.re (TauCeti.hillWI_mul_deriv_hillWII_sub hV.neg (E:ℂ) x)
  simpa [realFundamental,Matrix.det_fin_two,Complex.mul_re,
    TauCeti.hillWI_ofReal_im hV.neg,TauCeti.hillWII_ofReal_im hV.neg,mul_comm] using! h

theorem continuous_realFundamental_trace {V : ℝ → ℝ} (hV : Continuous V) (T : ℝ) :
    Continuous (fun E : ℝ => (realFundamental V E T) 0 0+(realFundamental V E T) 1 1) := by
  have h1 := Complex.continuous_re.comp
    ((TauCeti.differentiable_hillWI hV.neg T).continuous.comp Complex.continuous_ofReal)
  have h2 := Complex.continuous_re.comp
    ((TauCeti.differentiable_deriv_hillWII hV.neg T).continuous.comp Complex.continuous_ofReal)
  simpa [realFundamental,Function.comp_def]
    using! h1.add h2

theorem realFundamental_add_period {V : ℝ → ℝ} (hV : Continuous V) {T : ℝ}
    (hper : Function.Periodic V T) (E x : ℝ) :
    realFundamental V E (x+T)=realFundamental V E x*realFundamental V E T := by
  have hQper : Function.Periodic (-V) T := fun t => congrArg Neg.neg (hper t)
  have hI := congrArg Complex.re
    ((TauCeti.isHillSolution_hillWI (-V) (E:ℂ)).eq_add_of_periodic hV.neg hQper x)
  have hII := congrArg Complex.re
    ((TauCeti.isHillSolution_hillWII (-V) (E:ℂ)).eq_add_of_periodic hV.neg hQper x)
  have hdI := congrArg Complex.re
    ((TauCeti.isHillSolution_hillWI (-V) (E:ℂ)).deriv_eq_add_of_periodic hV.neg hQper x)
  have hdII := congrArg Complex.re
    ((TauCeti.isHillSolution_hillWII (-V) (E:ℂ)).deriv_eq_add_of_periodic hV.neg hQper x)
  simp only [Complex.add_re,Complex.mul_re,
    TauCeti.hillWI_ofReal_im hV.neg,TauCeti.hillWII_ofReal_im hV.neg,
    TauCeti.deriv_hillWI_ofReal_im hV.neg,TauCeti.deriv_hillWII_ofReal_im hV.neg,
    mul_zero,sub_zero] at hI hII hdI hdII
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [realFundamental,Matrix.mul_apply,Fin.sum_univ_two,mul_comm] using! hI
  · simpa [realFundamental,Matrix.mul_apply,Fin.sum_univ_two,mul_comm] using! hII
  · simpa [realFundamental,Matrix.mul_apply,Fin.sum_univ_two,mul_comm] using! hdI
  · simpa [realFundamental,Matrix.mul_apply,Fin.sum_univ_two,mul_comm] using! hdII

/-- Repeating one actual periodic potential block gives powers of its actual
monodromy, directly from the canonical ODE period-shift theorem. -/
theorem realFundamental_nat_period {V : ℝ → ℝ} (hV : Continuous V) {T : ℝ}
    (hper : Function.Periodic V T) (E : ℝ) (n : ℕ) :
    realFundamental V E ((n:ℝ)*T)=(realFundamental V E T)^n := by
  induction n with
  | zero => simp [realFundamental_zero hV]
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      realFundamental_add_period hV hper,ih,pow_succ]

/-- Hyperbolicity of an actual periodic Schrödinger monodromy yields genuine
transfer growth on every number of repeated blocks. -/
theorem actual_periodic_transfer_growth {V : ℝ → ℝ} (hV : Continuous V) {T : ℝ}
    (hper : Function.Periodic V T) {E : ℝ}
    (hhyper : 2 < |(realFundamental V E T) 0 0+(realFundamental V E T) 1 1|) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      Real.exp ((n:ℝ)*c) ≤ hsNorm (realFundamental V E ((n:ℝ)*T)) := by
  obtain ⟨c,hc,hgrowth⟩ := hyperbolic_transfer_power_growth (det_realFundamental hV E T) hhyper
  exact ⟨c,hc,fun n => by simpa only [realFundamental_nat_period hV hper] using! hgrowth n⟩

#print axioms det_realFundamental
#print axioms continuous_realFundamental_trace
#print axioms realFundamental_add_period
#print axioms realFundamental_nat_period
#print axioms actual_periodic_transfer_growth

end Cantor.ThinSpectrum

