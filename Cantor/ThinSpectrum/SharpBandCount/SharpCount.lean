module

public import Cantor.ThinSpectrum.SharpBandCount.Capacity
public import Cantor.ThinSpectrum.SharpBandCount.Incidence
public import Cantor.ThinSpectrum.WholeLineFloquet
public import Mathlib.Data.Set.Card

/-! # Exact periodic band count

This is the sharp auxiliary bound quoted as DFL Lemma 2.3: the number of
genuine Floquet bands meeting the closed window [-R,R] is at most
1+(T/pi)*sqrt(R+norm V). A band which only touches a window endpoint counts.
Closed gaps retain their two incident bands. The proof uses the actual
double-period operator and counts its full eigenspace dimensions.
-/

@[expose] public noncomputable section

namespace Cantor.ThinSpectrum.SharpBandCount

open Set IDS BandCount Cantor.Operators
open scoped BoundedContinuousFunction BigOperators

variable {T R : ℝ} [Fact (0<T)]

local instance sharpDoublePeriodPositive : Fact (0<2*T) := ⟨by have hT : 0<T := Fact.out;linarith⟩

theorem finite_band_count_le_cutoff (V : ℝ→ᵇℝ)
    (hper : Function.Periodic (V:ℝ→ℝ) T) (hR : 0≤R)
    (F : Finset (FloquetBand (discriminant V T)))
    (hF : ∀ b∈F,b.MeetsWindow R) :
    F.card≤cutoffIndex (2*T) (R+‖doublePotential V hper‖)+1 := by
  classical
  obtain ⟨E,hE,hincident⟩ := band_endpoint_budget R F hF
  have hbudget := sum_edgeCapacity_le_cutoff V hper hR E
    (fun e he=>abs_le.mpr (hE e he).1) (fun e he=>(hE e he).2)
  have hcap : (∑ e : E,bandCapacity (discriminant V T) e.val)=
      ∑ e : E,edgeCapacity V T e.val := rfl
  rw [hcap] at hincident
  exact count_le_cutoff_add_one hincident hbudget

theorem cutoff_add_one_le_sharp_bound (V : ℝ→ᵇℝ)
    (hper : Function.Periodic (V:ℝ→ℝ) T) :
    ((cutoffIndex (2*T) (R+‖doublePotential V hper‖)+1:ℕ):ℝ)≤
      1+(T/Real.pi)*Real.sqrt (R+‖V‖) := by
  have hT : 0<T := Fact.out
  letI : Fact (0<2*T) := ⟨by linarith⟩
  have hn : ‖doublePotential V hper‖≤‖V‖ := circlePotential_norm_le V _
  have hsqrt : Real.sqrt (R+‖doublePotential V hper‖)≤Real.sqrt (R+‖V‖) :=
    Real.sqrt_le_sqrt (by linarith [hn])
  have hmul := mul_le_mul_of_nonneg_left hsqrt (div_nonneg hT.le Real.pi_pos.le)
  have hcut := cutoffIndex_bound (T:=2*T) (C:=R+‖doublePotential V hper‖) (by linarith)
  have hid : (2*T/Real.pi)*Real.sqrt (R+‖doublePotential V hper‖)=
      2*((T/Real.pi)*Real.sqrt (R+‖doublePotential V hper‖)) := by ring
  rw [hid] at hcut
  push_cast
  nlinarith

theorem periodic_bands_meeting_window_finite (V : ℝ→ᵇℝ)
    (hper : Function.Periodic (V:ℝ→ℝ) T) (hR : 0≤R) :
    {b : FloquetBand (discriminant V T) | b.MeetsWindow R}.Finite := by
  classical
  by_contra hinf
  obtain ⟨F,hF,hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
    (cutoffIndex (2*T) (R+‖doublePotential V hper‖)+2)
  have hbound := finite_band_count_le_cutoff V hper hR F (fun b hb=>hF hb)
  omega

omit [Fact (0<T)] in
theorem periodic_band_count (V : ℝ→ᵇℝ) (hT : 0<T)
    (hper : Function.Periodic (V:ℝ→ℝ) T) (hR : 0≤R) :
    {b : FloquetBand (discriminant V T) | b.MeetsWindow R}.Finite ∧
      ({b : FloquetBand (discriminant V T) | b.MeetsWindow R}.ncard:ℝ)≤
        1+(T/Real.pi)*Real.sqrt (R+‖V‖) := by
  classical
  letI : Fact (0<T) := ⟨hT⟩
  have hfin := periodic_bands_meeting_window_finite V hper hR
  refine ⟨hfin,?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hnat := finite_band_count_le_cutoff V hper hR hfin.toFinset
    (fun b hb=>hfin.mem_toFinset.mp hb)
  exact (Nat.cast_le.mpr hnat).trans (cutoff_add_one_le_sharp_bound V hper)

omit [Fact (0<T)] in
theorem band_carrier_subset_actual_spectrum (V : ℝ→ᵇℝ) (hT : 0<T)
    (hper : Function.Periodic (V:ℝ→ℝ) T)
    (b : FloquetBand (discriminant V T)) : b.carrier⊆schrodingerSpectrum V := by
  intro e he
  apply (mem_schrodingerSpectrum_iff_abs_trace_le_two V hT hper).mpr
  change |discriminant V T e|≤2
  change b.left≤e ∧ e≤b.right at he
  rcases eq_or_lt_of_le he.1 with hleft | hleft
  · rw [←hleft]
    exact b.left_edge.le
  · rcases eq_or_lt_of_le he.2 with hright | hright
    · rw [hright]
      exact b.right_edge.le
    · exact (b.elliptic e ⟨hleft,hright⟩).le

#print axioms finite_band_count_le_cutoff
#print axioms periodic_bands_meeting_window_finite
#print axioms periodic_band_count
#print axioms band_carrier_subset_actual_spectrum

end Cantor.ThinSpectrum.SharpBandCount
