module

public import Cantor.ThinSpectrum.BandCount.FreeGap
public import Mathlib.Data.Int.Interval

/-! # Injecting an actual Schrödinger spectral window into low Fourier modes

Bounded real multiplication changes the actual Laplacian norm by at most
the potential norm. The proved high-frequency gap therefore forces the
low-frequency map to be injective on the actual spectral projection range.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum.BandCount

open TauCeti CircleSobolev Cantor.Operators Set

variable {T : ℝ} [Fact (0 < T)]

def periodicWindow (V : C(AddCircle T, ℝ)) (R : ℝ) : PeriodicL2 →L[ℂ] PeriodicL2 :=
  window (periodicSchrodinger T V) (periodicSchrodinger_isSelfAdjoint V) R

def windowFourierMap (V : C(AddCircle T, ℝ)) (R : ℝ) (N : ℕ) :
    (periodicWindow V R).range →ₗ[ℂ] (Icc (-(N:ℤ)) (N:ℤ) → ℂ) :=
  (lowFourierMap N).comp (periodicWindow V R).range.subtype

theorem windowFourierMap_injective (V : C(AddCircle T, ℝ)) {R c : ℝ} (hR : 0 ≤ R)
    (N : ℕ) (hc : R+‖V‖ < c)
    (hfrequency : ∀ n : ℤ, (2*Real.pi*(n:ℝ)/T)^2 < c → -(N:ℤ) ≤ n ∧ n ≤ (N:ℤ)) :
    Function.Injective (windowFourierMap V R N) := by
  have hzero : ∀ x : (periodicWindow V R).range, windowFourierMap V R N x=0 → x=0 := by
    intro x hx
    have hcoeff := (lowFourierMap_eq_zero_iff N (x : PeriodicL2)).mp hx
    have hd := window_mem_domain (periodicSchrodinger T V)
      (periodicSchrodinger_isSelfAdjoint V) R x.property
    let u : (periodicSchrodinger T V).domain := ⟨x,hd⟩
    let v : (laplacianRealization ℂ T).domain := ⟨x,hd⟩
    have hgap := free_norm_gap v (by linarith [norm_nonneg V] : 0 ≤ c) (fun n hn =>
      hcoeff n (hfrequency n hn).1 (hfrequency n hn).2)
    have hA := window_action_norm_le (periodicSchrodinger T V)
      (periodicSchrodinger_isSelfAdjoint V) hR x.property
    have hB := periodicPotentialOp_apply_norm_le V (x : PeriodicL2)
    have haction : laplacianRealization ℂ T v=periodicSchrodinger T V u-
        periodicPotentialOp V (x : PeriodicL2) := by
      rw [periodicSchrodinger_action]
      change laplacianRealization ℂ T v=periodicPotentialOp V (x : PeriodicL2)+
        laplacianRealization ℂ T v-periodicPotentialOp V (x : PeriodicL2)
      abel
    have hupper : ‖laplacianRealization ℂ T v‖ ≤ (R+‖V‖)*‖(x : PeriodicL2)‖ := by
      rw [haction]
      exact (norm_sub_le _ _).trans (by nlinarith)
    have hnorm : ‖(x : PeriodicL2)‖=0 := by
      have hnonneg := norm_nonneg (x : PeriodicL2)
      change c*‖(x : PeriodicL2)‖ ≤ _ at hgap
      nlinarith
    exact Subtype.ext (norm_eq_zero.mp hnorm)
  intro x y hxy
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub,hxy,sub_self]

theorem periodicWindow_finiteDimensional (V : C(AddCircle T, ℝ)) {R c : ℝ}
    (hR : 0 ≤ R) (N : ℕ) (hc : R+‖V‖ < c)
    (hfrequency : ∀ n : ℤ, (2*Real.pi*(n:ℝ)/T)^2 < c → -(N:ℤ) ≤ n ∧ n ≤ (N:ℤ)) :
    FiniteDimensional ℂ (periodicWindow V R).range :=
  FiniteDimensional.of_injective (windowFourierMap V R N)
    (windowFourierMap_injective V hR N hc hfrequency)

theorem periodicWindow_finrank_le (V : C(AddCircle T, ℝ)) {R c : ℝ}
    (hR : 0 ≤ R) (N : ℕ) (hc : R+‖V‖ < c)
    (hfrequency : ∀ n : ℤ, (2*Real.pi*(n:ℝ)/T)^2 < c → -(N:ℤ) ≤ n ∧ n ≤ (N:ℤ)) :
    Module.finrank ℂ (periodicWindow V R).range ≤ 2*N+1 := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (windowFourierMap_injective V hR N hc hfrequency)
  have hcard : Fintype.card (Icc (-(N:ℤ)) (N:ℤ))=2*N+1 := by
    have hi := Int.card_fintype_Icc_of_le (-(N:ℤ)) (N:ℤ)
      (show -(N:ℤ) ≤ (N:ℤ)+1 by omega)
    omega
  simpa only [Module.finrank_pi,Module.finrank_self,mul_one,hcard] using h

#print axioms windowFourierMap_injective
#print axioms periodicWindow_finrank_le

end Cantor.ThinSpectrum.BandCount
