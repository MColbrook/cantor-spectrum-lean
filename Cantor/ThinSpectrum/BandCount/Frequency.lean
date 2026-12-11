module

public import Cantor.ThinSpectrum.BandCount.FourierInjection
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # The quantitative Fourier cutoff

The cutoff is the floor of T sqrt(R+Q)/(2 pi). The first omitted kinetic
frequency lies strictly above R+Q, so the exact spectral-window dimension
bound is at most 1+(T/pi)sqrt(R+Q). All arithmetic is kernel checked.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum.BandCount

open TauCeti CircleSobolev Cantor.Operators Set

def cutoffIndex (T C : ℝ) : ℕ := ⌊T*Real.sqrt C/(2*Real.pi)⌋₊

theorem frequency_inside_cutoff (T : ℝ) (hT : 0 < T) (N : ℕ) {n : ℤ}
    (hn : (2*Real.pi*(n:ℝ)/T)^2 < (2*Real.pi*((N:ℝ)+1)/T)^2) :
    -(N:ℤ) ≤ n ∧ n ≤ (N:ℤ) := by
  by_contra hncut
  have habsInt : (N:ℤ)+1 ≤ |n| := by
    have hpos := le_abs_self n
    have hneg := neg_le_abs n
    omega
  have habs : (N:ℝ)+1 ≤ |(n:ℝ)| := by exact_mod_cast habsInt
  have hk : 0 < 2*Real.pi/T := div_pos (by positivity) hT
  have hmul := mul_le_mul_of_nonneg_left habs hk.le
  have hnorm : (2*Real.pi/T)*|(n:ℝ)|=|2*Real.pi*(n:ℝ)/T| := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)),
      abs_of_pos Real.pi_pos,abs_of_pos hT]
    ring
  rw [hnorm] at hmul
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (2*Real.pi/T)*((N:ℝ)+1)) hmul 2
  rw [sq_abs] at hsq
  have hid : (2*Real.pi/T)*((N:ℝ)+1)=2*Real.pi*((N:ℝ)+1)/T := by ring
  rw [hid] at hsq
  exact not_lt_of_ge hsq hn

theorem cutoffIndex_gap {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) :
    C < (2*Real.pi*((cutoffIndex T C:ℝ)+1)/T)^2 := by
  have hfloor := Nat.lt_floor_add_one (T*Real.sqrt C/(2*Real.pi))
  change T*Real.sqrt C/(2*Real.pi) < (cutoffIndex T C:ℝ)+1 at hfloor
  have hscaled := (div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mp hfloor
  have hfreq : Real.sqrt C < 2*Real.pi*((cutoffIndex T C:ℝ)+1)/T := by
    apply (lt_div_iff₀ hT).mpr
    nlinarith
  nlinarith [Real.sqrt_nonneg C,Real.sq_sqrt hC]

theorem cutoffIndex_bound {T C : ℝ} (hT : 0 ≤ T) :
    (2*cutoffIndex T C+1:ℝ) ≤ 1+(T/Real.pi)*Real.sqrt C := by
  have hfloor := Nat.floor_le (by positivity : 0 ≤ T*Real.sqrt C/(2*Real.pi))
  change (cutoffIndex T C:ℝ) ≤ T*Real.sqrt C/(2*Real.pi) at hfloor
  have hscaled := (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).mp hfloor
  have hid : 1+(T/Real.pi)*Real.sqrt C=(Real.pi+T*Real.sqrt C)/Real.pi := by field_simp
  rw [hid]
  apply (le_div_iff₀ Real.pi_pos).mpr
  nlinarith

theorem periodicWindow_finrank_bound (T : ℝ) [Fact (0 < T)]
    (V : C(AddCircle T, ℝ)) {R : ℝ} (hR : 0 ≤ R) :
    (Module.finrank ℂ (periodicWindow V R).range:ℝ) ≤
      1+(T/Real.pi)*Real.sqrt (R+‖V‖) := by
  let N := cutoffIndex T (R+‖V‖)
  have hT : 0 < T := Fact.out
  have hgap := cutoffIndex_gap hT (add_nonneg hR (norm_nonneg V))
  have hdim := periodicWindow_finrank_le V hR N hgap
    (fun n hn => frequency_inside_cutoff T hT N hn)
  have hdimReal : (Module.finrank ℂ (periodicWindow V R).range:ℝ) ≤ (2*N+1:ℕ) := by exact_mod_cast hdim
  exact hdimReal.trans (by simpa only [N,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    using cutoffIndex_bound (C := R+‖V‖) hT.le)

#print axioms frequency_inside_cutoff
#print axioms cutoffIndex_gap
#print axioms periodicWindow_finrank_bound

end Cantor.ThinSpectrum.BandCount
