module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The exact stretched-exponential covering scale

A fixed polynomial loss in an exponentially small periodic spectrum is
absorbed into exp(-sqrt T) for all sufficiently large T. The exponent is the
one in the manuscript; it is not rounded or replaced by a slower scale.

This reuses Mathlib's real-power/exponential limit theorem, from the work of
Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne, Sébastien Gouëzel,
Rémy Degenne and David Loeffler (Apache-2.0).
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Filter
open scoped Topology

theorem eventually_sqrt_le_half_linear {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, Real.sqrt T ≤ (c/2)*T := by
  filter_upwards [Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (2/c)),
    eventually_ge_atTop (0:ℝ)] with T hlarge hT
  have hbig : 2 ≤ Real.sqrt T*c := (div_le_iff₀ hc).mp hlarge
  have hmul := mul_le_mul_of_nonneg_right hbig (Real.sqrt_nonneg T)
  have hproduct : (Real.sqrt T*c)*Real.sqrt T=c*T := by
    calc
      _ = c*(Real.sqrt T)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hT]
  rw [hproduct] at hmul
  linarith

theorem eventually_polynomial_exp_lt_exp_neg_sqrt (C p : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, C*T^p*Real.exp (-c*T) < Real.exp (-Real.sqrt T) := by
  have hhalf : 0 < c/2 := by linarith
  have hlimit : Tendsto (fun T : ℝ => C*(T^p*Real.exp (-(c/2)*T))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (c/2) hhalf)
  have hsmall : ∀ᶠ T : ℝ in atTop, C*T^p*Real.exp (-(c/2)*T) < 1 := by
    simpa only [mul_assoc] using hlimit.eventually_lt_const (by norm_num : (0:ℝ)<1)
  filter_upwards [hsmall,eventually_sqrt_le_half_linear hc] with T hsmallT hsqrt
  calc
    C*T^p*Real.exp (-c*T) =
        (C*T^p*Real.exp (-(c/2)*T))*Real.exp (-(c/2)*T) := by
      rw [mul_assoc (C*T^p),← Real.exp_add]
      congr 2
      ring
    _ < Real.exp (-(c/2)*T) := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hsmallT (Real.exp_pos _)
    _ ≤ Real.exp (-Real.sqrt T) := Real.exp_le_exp.mpr (by linarith)

theorem eventually_polynomial_exp_lt_exp_neg_sqrt_sequence (C p : ℝ) {c : ℝ}
    (hc : 0 < c) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    ∀ᶠ n : ℕ in atTop,
      C*(T n)^p*Real.exp (-c*T n) < Real.exp (-Real.sqrt (T n)) :=
  hT.eventually (eventually_polynomial_exp_lt_exp_neg_sqrt C p hc)

#print axioms eventually_sqrt_le_half_linear
#print axioms eventually_polynomial_exp_lt_exp_neg_sqrt
#print axioms eventually_polynomial_exp_lt_exp_neg_sqrt_sequence

end Cantor.ThinSpectrum
