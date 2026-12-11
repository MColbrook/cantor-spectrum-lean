module

public import Cantor.ThinSpectrum.BandCount.Edges
public import Cantor.ThinSpectrum.BandCount.IntervalCover
public import Cantor.ThinSpectrum.WholeLineFloquet

/-! # Actual finite covers of periodic whole-line spectra

Every cover interval has the prescribed length delta, and the number is
at most 3+(2T/pi)sqrt(R+norm V). Both the set covered and the edge count
come from the genuine continuum Schrödinger operators. The narrow-band
input is the ordinary interval estimate proved by the concatenation chain.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum.BandCount

open TauCeti CircleSobolev Cantor.Operators Set IDS
open scoped BoundedContinuousFunction

theorem exists_spectral_interval_cover (V : ℝ →ᵇ ℝ) {T R delta : ℝ} (hT : 0 < T)
    (hper : Function.Periodic (V:ℝ→ℝ) T) (hR : 0 ≤ R) (hdelta : 0 ≤ delta)
    (hnarrow : ∀ a b : ℝ, a<b → Ioo a b⊆Icc (-R) R →
      (∀ E∈Ioo a b, |discriminant V T E|<2) → b-a ≤ delta) :
    ∃ S : Finset ℝ, (S.card:ℝ) ≤ 3+((2*T)/Real.pi)*Real.sqrt (R+‖V‖) ∧
      ∀ E∈schrodingerSpectrum V ∩ Icc (-R) R, ∃ a∈S, E∈Icc a (a+delta) := by
  classical
  letI : Fact (0 < 2*T) := ⟨by linarith⟩
  have hper2 : Function.Periodic (V:ℝ→ℝ) (2*T) := by
    simpa only [two_nsmul,two_mul] using hper.nsmul 2
  let W := circlePotential V hper2
  let P := periodicSchrodinger (2*T) W
  let Q := P.realSpectrum ∩ Icc (-R) R
  have hfinite : Q.Finite := by
    simpa only [Q,inter_comm] using finite_realSpectrum_Icc_of_hasCompactResolvent P
      (periodicSchrodinger_hasCompactResolvent W) (-R) R
  let F := hfinite.toFinset
  let S := insert (-R) (insert R F)
  have hcardNat : S.card ≤ Q.ncard+2 := by
    have h1 := Finset.card_insert_le (-R) (insert R F)
    have h2 := Finset.card_insert_le R F
    have hF : F.card=Q.ncard := (Set.ncard_eq_toFinset_card Q hfinite).symm
    change (insert (-R) (insert R F)).card ≤ _
    omega
  have hcount := periodicSpectrum_ncard_bound (2*T) W hR
  have hcountReal : (Q.ncard:ℝ) ≤ (2*cutoffIndex (2*T) (R+‖W‖)+1:ℕ) := by exact_mod_cast hcount
  have hmode := cutoffIndex_bound (T := 2*T) (C := R+‖W‖) (by linarith : 0 ≤ 2*T)
  have hcardReal : (S.card:ℝ) ≤ (Q.ncard:ℝ)+2 := by exact_mod_cast hcardNat
  have hnorm : ‖W‖ ≤ ‖V‖ := circlePotential_norm_le V hper2
  have hsqrt : Real.sqrt (R+‖W‖) ≤ Real.sqrt (R+‖V‖) := Real.sqrt_le_sqrt (by linarith)
  have hcoef : 0 ≤ (2*T)/Real.pi := by positivity
  have hcard : (S.card:ℝ) ≤ 3+((2*T)/Real.pi)*Real.sqrt (R+‖V‖) := by
    norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hcountReal
    have hbase : (S.card:ℝ) ≤ 3+((2*T)/Real.pi)*Real.sqrt (R+‖W‖) := by
      linarith only [hmode,hcountReal,hcardReal]
    exact hbase.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt hcoef))
  have hA : -R∈S := Finset.mem_insert_self _ _
  have hB : R∈S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hedge : ∀ E∈Icc (-R) R, |discriminant V T E|=2 → E∈S := by
    intro E hE he
    have hspec : E∈P.realSpectrum := edge_mem_double_period_spectrum hT V hper E he
    have hEF : E∈F := hfinite.mem_toFinset.mpr ⟨hspec,hE⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hEF)
  have hcontinuous : Continuous (discriminant V T) := continuous_realFundamental_trace V.continuous T
  refine ⟨S,hcard,fun E hE => ?_⟩
  exact interval_cover_of_finite_edges hcontinuous hdelta S hA hB hedge hnarrow E hE.2
    ((mem_schrodingerSpectrum_iff_abs_trace_le_two V hT hper).mp hE.1)

#print axioms exists_spectral_interval_cover

end Cantor.ThinSpectrum.BandCount
