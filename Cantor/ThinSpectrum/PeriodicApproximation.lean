module

public import Cantor.ThinSpectrum.StretchedBandWidth
public import Cantor.ThinSpectrum.CommonPeriodCover
public import Cantor.ThinSpectrum.BandCount.SpectralCover

/-!
# Actual periodic spectral covers at the exact stretched-exponential scale

The interval count is linear in the actual period, and each actual spectrum
covering interval has width exp(-sqrt(period)). The finite resolvent family,
or the pointwise genuine resolvent perturbation producing it, remains an
explicit intermediate input until the separate gap-opening proof is supplied.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set Cantor.Operators IDS
open scoped BoundedContinuousFunction

def spectralCoverCoefficient (V : ℝ →ᵇ ℝ) (R epsilon : ℝ) : ℝ :=
  3+(2/Real.pi)*Real.sqrt (R+(‖V‖+epsilon))

theorem spectralCoverCoefficient_pos (V : ℝ →ᵇ ℝ) (R epsilon : ℝ) :
    0 < spectralCoverCoefficient V R epsilon := by
  unfold spectralCoverCoefficient
  positivity

theorem exists_large_periodic_cover_from_family (V : ℝ →ᵇ ℝ) {ell : ℕ} (hell : 0 < ell)
    (W : Fin ell → ℝ →ᵇ ℝ) {T epsilon R : ℝ} (hT : 0 < T)
    (hepsilon : 0 < epsilon) (hR : 0 ≤ R)
    (hper : Function.Periodic (V : ℝ → ℝ) T)
    (hWper : ∀ j, Function.Periodic (W j : ℝ → ℝ) T)
    (hclose : ∀ j, ‖W j-V‖ < epsilon)
    (hcover : ∀ E∈Icc (-R) R, ∃ j, E∉schrodingerSpectrum (W j)) (A : ℝ) :
    ∃ N : ℕ, 0 < N ∧ A ≤ (N:ℝ)*T ∧ ∃ U : ℝ →ᵇ ℝ,
      Function.Periodic (U : ℝ → ℝ) ((N:ℝ)*T) ∧ ‖U-V‖ < epsilon ∧ ∃ S : Finset ℝ,
      (S.card:ℝ) ≤ spectralCoverCoefficient V R epsilon*((N:ℝ)*T) ∧
      ∀ E∈schrodingerSpectrum U ∩ Icc (-R) R, ∃ a∈S,
        E∈Icc a (a+Real.exp (-Real.sqrt ((N:ℝ)*T))) := by
  obtain ⟨n,hlarge,U,hUp,hUn,hUb,hWidth⟩ := exists_large_narrow_periodic_approximation
    V hell W hT hepsilon hR hper hWper hclose hcover (max A 1)
  let L := blockPeriod ell n T
  have hL1 : 1 ≤ L := (le_max_right A 1).trans hlarge
  have hL : 0 < L := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hL1
  obtain ⟨S,hScard,hScover⟩ := BandCount.exists_spectral_interval_cover U hL hUp hR
    (Real.exp_nonneg _) (fun a b hab hwindow helliptic => (hWidth a b hab hwindow helliptic).le)
  have hnorm : ‖U‖ ≤ ‖V‖+epsilon :=
    (BoundedContinuousFunction.norm_le (by positivity)).mpr (fun x => by
      simpa only [Real.norm_eq_abs] using hUb x)
  have hroot : Real.sqrt (R+‖U‖) ≤ Real.sqrt (R+(‖V‖+epsilon)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hcard : (S.card:ℝ) ≤ spectralCoverCoefficient V R epsilon*L := by
    calc
      _ ≤ 3+((2*L)/Real.pi)*Real.sqrt (R+‖U‖) := hScard
      _ ≤ 3+((2*L)/Real.pi)*Real.sqrt (R+(‖V‖+epsilon)) :=
        add_le_add (le_refl 3) (mul_le_mul_of_nonneg_left hroot
          (by positivity : 0 ≤ (2*L)/Real.pi))
      _ ≤ _ := by
        unfold spectralCoverCoefficient
        have heq : ((2*L)/Real.pi)*Real.sqrt (R+(‖V‖+epsilon))=
            ((2/Real.pi)*Real.sqrt (R+(‖V‖+epsilon)))*L := by ring
        rw [heq]
        nlinarith
  let N := ell*(n+2)
  have hN : 0 < N := Nat.mul_pos hell (by omega)
  have hperiod : (N:ℝ)*T=L := by dsimp [N,L,blockPeriod,blockWidth]; push_cast; ring
  refine ⟨N,hN,?_,U,?_,hUn,S,?_,?_⟩
  · rw [hperiod]
    exact (le_max_left A 1).trans hlarge
  · rwa [hperiod]
  · rwa [hperiod]
  · rw [hperiod]
    exact hScover

theorem exists_large_periodic_cover_from_pointwise (V : ℝ →ᵇ ℝ) {T epsilon R : ℝ}
    (hT : 0 < T) (hepsilon : 0 < epsilon) (hR : 0 ≤ R)
    (hper : Function.Periodic (V : ℝ → ℝ) T)
    (hpoint : ∀ E∈Icc (-R) R, ∃ N : ℕ, 0 < N ∧ ∃ W : ℝ →ᵇ ℝ,
      Function.Periodic (W : ℝ → ℝ) ((N:ℝ)*T) ∧ ‖W-V‖ < epsilon ∧ E∉schrodingerSpectrum W)
    (A : ℝ) :
    ∃ N : ℕ, 0 < N ∧ A ≤ (N:ℝ)*T ∧ ∃ U : ℝ →ᵇ ℝ,
      Function.Periodic (U : ℝ → ℝ) ((N:ℝ)*T) ∧ ‖U-V‖ < epsilon ∧ ∃ S : Finset ℝ,
      (S.card:ℝ) ≤ spectralCoverCoefficient V R epsilon*((N:ℝ)*T) ∧
      ∀ E∈schrodingerSpectrum U ∩ Icc (-R) R, ∃ a∈S,
        E∈Icc a (a+Real.exp (-Real.sqrt ((N:ℝ)*T))) := by
  obtain ⟨N0,hN0,ell,hell,W,hWp,hWclose,hcover⟩ :=
    finite_common_period_resolvent_cover V hT hR hpoint
  have hT0 : 0 < (N0:ℝ)*T := mul_pos (by exact_mod_cast hN0) hT
  obtain ⟨N1,hN1,hlarge,U,hUp,hUn,S,hSc,hScover⟩ :=
    exists_large_periodic_cover_from_family V hell W hT0 hepsilon hR (hper.nat_mul N0)
      hWp hWclose hcover A
  refine ⟨N1*N0,Nat.mul_pos hN1 hN0,?_,U,?_,hUn,S,?_,?_⟩
  · simpa only [Nat.cast_mul,mul_assoc] using hlarge
  · simpa only [Nat.cast_mul,mul_assoc] using hUp
  · simpa only [Nat.cast_mul,mul_assoc] using hSc
  · simpa only [Nat.cast_mul,mul_assoc] using hScover

#print axioms spectralCoverCoefficient_pos
#print axioms exists_large_periodic_cover_from_family
#print axioms exists_large_periodic_cover_from_pointwise

end Cantor.ThinSpectrum
