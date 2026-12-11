module

public import Cantor.ThinSpectrum.BlockConcatenation
public import Mathlib.Data.Nat.Cast.Order.Ring

/-! # Floor bookkeeping for every sufficiently large original superperiod -/

@[expose] public noncomputable section

namespace Cantor.ThinSpectrum

theorem paddedBlock_fits {ell multiplier N : ℕ} {T : ℝ} (hT : 0<T)
    (hN : 4*ell*multiplier≤N) :
    blockPeriod ell (N/(2*ell*multiplier)) ((multiplier:ℝ)*T)≤(N:ℝ)*T := by
  have hquot : ((N/(2*ell*multiplier):ℕ):ℝ)*(2*(ell:ℝ)*(multiplier:ℝ))≤(N:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self N (2*ell*multiplier)
  have hlarge : 4*(ell:ℝ)*(multiplier:ℝ)≤(N:ℝ) := by exact_mod_cast hN
  dsimp only [blockPeriod,blockWidth]
  calc
    (ell:ℝ)*((((N/(2*ell*multiplier):ℕ):ℝ)+2)*((multiplier:ℝ)*T))=
        ((ell:ℝ)*(multiplier:ℝ)*(((N/(2*ell*multiplier):ℕ):ℝ)+2))*T := by ring
    _≤(N:ℝ)*T := mul_le_mul_of_nonneg_right (by nlinarith [hquot,hlarge]) hT.le

theorem quotient_cast_lower {N m : ℕ} (hm : 0<m) :
    (N:ℝ)/(m:ℝ)-1≤((N/m:ℕ):ℝ) := by
  have hmod := Nat.mod_lt N hm
  have hdiv := Nat.mod_add_div N m
  have hfloor : N<(N/m+1)*m := by nlinarith
  have hfloor' : (N:ℝ)<(((N/m:ℕ):ℝ)+1)*(m:ℝ) := by exact_mod_cast hfloor
  have hmr : (0:ℝ)<m := by exact_mod_cast hm
  have hd : (N:ℝ)/(m:ℝ)<((N/m:ℕ):ℝ)+1 := (div_lt_iff₀ hmr).mpr hfloor'
  linarith

#print axioms paddedBlock_fits
#print axioms quotient_cast_lower

end Cantor.ThinSpectrum
