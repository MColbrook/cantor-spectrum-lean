module

public import Cantor.InverseSpectral.DirectCauchy.OriginalHarmonicTestDomination
public import Cantor.InverseSpectral.DirectCauchy.OriginalHarmonicBallPositive
public import Cantor.InverseSpectral.DirectCauchy.TestMeasure.TestToSet
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Actual carrier Lebesgue measure is absolutely continuous to harmonic measure

Two genuine carrier-centred unit balls cover the unit carrier. The
proved local set inequality and actual positive harmonic mass on those
balls remove every harmonic-null carrier subset. The exact density
identity then proves strict positivity of any representing nonnegative
density almost everywhere on the carrier. No positive-density or
reverse-absolute-continuity premise is inserted in the original wrapper.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal

theorem restricted_volume_absolutelyContinuous_of_unit_ball_domination
    {K : Set ℝ} (hK : IsCompact K) (hK01 : K⊆Icc (0:ℝ) 1) (h0 : 0∈K) (h1 : 1∈K)
    (mu : Measure ℝ) [IsFiniteMeasure mu] {C : ℝ} (hdom : HasBallMeasureDomination K mu C)
    (hp0 : 0<mu.real (ball (0:ℝ) 1)) (hp1 : 0<mu.real (ball (1:ℝ) 1)) :
    volume.restrict K≪mu := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hSzero
  have hlocal (c : ℝ) (hc : c∈K) (hpc : 0<mu.real (ball c 1)) :
      volume (K∩(S∩ball c 1))=0 := by
    have hmuF : mu (S∩ball c 1)=0 := measure_mono_null inter_subset_left hSzero
    have hmuFr : mu.real (S∩ball c 1)=0 := by simp only [Measure.real,hmuF,ENNReal.toReal_zero]
    have h := hdom c hc 1 (by norm_num) le_rfl (S∩ball c 1)
      (hS.inter measurableSet_ball) inter_subset_right
    rw [hmuFr,mul_zero] at h
    have hmul : mu.real (ball c 1)*volume.real (K∩(S∩ball c 1))=0 :=
      le_antisymm h (mul_nonneg measureReal_nonneg measureReal_nonneg)
    have hv : volume.real (K∩(S∩ball c 1))=0 :=
      (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hpc)
    exact (measureReal_eq_zero_iff
      (measure_ne_top_of_subset inter_subset_left hK.measure_lt_top.ne)).mp hv
  have hz0 := hlocal 0 h0 hp0
  have hz1 := hlocal 1 h1 hp1
  have hsplit : K∩S⊆(K∩(S∩ball (0:ℝ) 1))∪(K∩(S∩ball (1:ℝ) 1)) := by
    rintro x ⟨hxK,hxS⟩
    have hx01 := hK01 hxK
    by_cases hx : x<1
    · refine Or.inl ⟨hxK,hxS,?_⟩
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx01.1]
      exact hx
    · have hxeq : x=1 := le_antisymm hx01.2 (le_of_not_gt hx)
      refine Or.inr ⟨hxK,hxS,?_⟩
      rw [hxeq]
      exact mem_ball_self (by norm_num)
  have hKS : volume (K∩S)=0 := measure_mono_null hsplit (measure_union_null hz0 hz1)
  rw [Measure.restrict_apply hS,inter_comm]
  exact hKS

theorem actual_original_restricted_volume_absolutelyContinuous {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (mu : Measure (compactSpectrum E)) (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) :
    volume.restrict (compactSpectrum E)≪mu.map Subtype.val := by
  letI : IsProbabilityMeasure mu := hmu.1
  obtain ⟨C,hC,htest⟩ := actual_original_harmonic_test_domination hE hmin hU hk hden mu hmu
  have hdom := ball_measure_domination_of_test_domination (isCompact_compactSpectrum hE hmin)
    (mu.map Subtype.val) (zero_le_one.trans hC) htest
  apply restricted_volume_absolutelyContinuous_of_unit_ball_domination
    (isCompact_compactSpectrum hE hmin) (compactSpectrum_subset_unit_interval hmin)
    (compactSpectrum_endpoints hmin).1 (compactSpectrum_endpoints hmin).2 (mu.map Subtype.val) hdom
  · exact actual_original_infinity_harmonic_measure_ball_pos hE hmin hU hk hden mu hmu
      (compactSpectrum_endpoints hmin).1 (by norm_num)
  · exact actual_original_infinity_harmonic_measure_ball_pos hE hmin hU hk hden mu hmu
      (compactSpectrum_endpoints hmin).2 (by norm_num)

theorem density_pos_ae_of_restricted_volume_absolutelyContinuous {K : Set ℝ}
    {mu : Measure ℝ} (hrev : volume.restrict K≪mu) {w : ℝ→ℝ}
    (hwm : Measurable w) (hw0 : ∀x,0≤w x)
    (hrepr : volume.withDensity (fun x => ENNReal.ofReal (w x))=mu) :
    ∀ᵐ(x : ℝ) ∂volume.restrict K,0<w x := by
  have hS : MeasurableSet {x : ℝ|w x=0} := hwm (measurableSet_singleton (0:ℝ))
  have hnull : mu {x : ℝ|w x=0}=0 := by
    rw [←hrepr,withDensity_apply _ hS]
    have heq : (fun x : ℝ => ENNReal.ofReal (w x))=ᵐ[volume.restrict {x : ℝ|w x=0}]
        (fun _ => (0:ℝ≥0∞)) := by
      filter_upwards [ae_restrict_mem hS] with x hx
      change w x=0 at hx
      change ENNReal.ofReal (w x)=0
      rw [hx,ENNReal.ofReal_zero]
    rw [lintegral_congr_ae heq]
    simp
  have hne : ∀ᵐx ∂mu,w x≠0 := by simpa only [ae_iff,not_not] using! hnull
  filter_upwards [hrev.ae_le hne] with x hx
  exact lt_of_le_of_ne (hw0 x) (Ne.symm hx)

theorem actual_original_harmonic_density_pos {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (mu : Measure (compactSpectrum E)) (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    {w : ℝ→ℝ} (hwm : Measurable w) (hw0 : ∀x,0≤w x)
    (hrepr : volume.withDensity (fun x => ENNReal.ofReal (w x))=mu.map Subtype.val) :
    ∀ᵐ(x : ℝ) ∂volume.restrict (compactSpectrum E),0<w x :=
  density_pos_ae_of_restricted_volume_absolutelyContinuous
    (actual_original_restricted_volume_absolutelyContinuous hE hmin hU hk hden mu hmu) hwm hw0 hrepr

#print axioms restricted_volume_absolutelyContinuous_of_unit_ball_domination
#print axioms actual_original_restricted_volume_absolutelyContinuous
#print axioms density_pos_ae_of_restricted_volume_absolutelyContinuous
#print axioms actual_original_harmonic_density_pos

end Cantor.InverseSpectral.DirectCauchy
