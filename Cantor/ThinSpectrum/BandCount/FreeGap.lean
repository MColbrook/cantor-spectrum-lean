module

public import Cantor.ThinSpectrum.BandCount.Window
public import Cantor.Operators.Periodic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Exact Fourier cutoff for the actual periodic Laplacian

Parseval's coefficient comparison proves a genuine high-frequency norm gap.
The low-frequency coefficient map has the ordinary finite-dimensional target
of indices -N,...,N. This will give a quantitative spectral-window count.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum.BandCount

open TauCeti CircleSobolev Cantor.Operators Set

variable {T : ℝ}

theorem free_norm_gap (u : (laplacianRealization ℂ T).domain) {c : ℝ} (hc : 0 ≤ c)
    (hzero : ∀ n : ℤ, (2*Real.pi*(n:ℝ)/T)^2 < c → (u : PeriodicL2).coeff n=0) :
    c*‖(u : PeriodicL2)‖ ≤ ‖laplacianRealization ℂ T u‖ := by
  have h := CircleSobolev.norm_le_of_forall_le
    (a := laplacianRealization ℂ T u) (b := (c:ℂ) • (u : PeriodicL2)) (C := 1) (fun n => by
      simp only [weight_zero_left,coeff_smul,Pi.smul_apply,coeff_laplacianRealization_apply,
        one_mul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (2*Real.pi*(n:ℝ)/T)),abs_of_nonneg hc]
      by_cases hn : (2*Real.pi*(n:ℝ)/T)^2 < c
      · rw [hzero n hn,norm_zero,mul_zero,mul_zero]
      · exact mul_le_mul_of_nonneg_right (le_of_not_gt hn) (norm_nonneg _))
  simpa only [one_mul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc] using h

def lowFourierMap (N : ℕ) : PeriodicL2 →ₗ[ℂ] (Icc (-(N:ℤ)) (N:ℤ) → ℂ) where
  toFun f n := f.coeff n
  map_add' f g := by ext n; simp
  map_smul' z f := by ext n; simp

theorem lowFourierMap_eq_zero_iff (N : ℕ) (f : PeriodicL2) :
    lowFourierMap N f=0 ↔ ∀ n : ℤ, -(N:ℤ) ≤ n → n ≤ (N:ℤ) → f.coeff n=0 := by
  constructor
  · intro h n hn₁ hn₂
    exact congrFun h ⟨n,hn₁,hn₂⟩
  · intro h
    ext n
    exact h n n.property.1 n.property.2

#print axioms free_norm_gap
#print axioms lowFourierMap_eq_zero_iff

end Cantor.ThinSpectrum.BandCount
