module

public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasureTestDomination

/-! # Original hypotheses discharge every continuous-test domination input

Only the original homogeneous unbounded closed spectral set is assumed.
Its actual prefixes construct the positive compact Green potential,
range-preserving Dirichlet solutions and the actual harmonic measure.
The preceding analytic comparison gives the literal real-line test
inequality. No additional boundary, measure or Hardy hypothesis remains.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem actual_original_harmonic_test_domination {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
    (hden : ∀x ∈ E, ∀r : ℝ, 0 < r →
      ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
    (mu : Measure (compactSpectrum E)) (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) :
    ∃A : ℝ, 1 ≤ A ∧ HasBallTestDomination (compactSpectrum E) (mu.map Subtype.val) A := by
  let kap : ℝ := min kappa 1
  have hkap : 0 < kap := lt_min hk (by norm_num)
  have hkap1 : kap ≤ 1 := min_le_right _ _
  have hd : ∀x ∈ E, ∀r : ℝ, 0 < r →
      ENNReal.ofReal (kap*r) ≤ volume (E ∩ Ioo (x-r) (x+r)) := by
    intro x hx r hr
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)).trans
      (hden x hx r hr)
  obtain ⟨enum,D,labels,ha,hb,c,hc,s,hs,hroot⟩ :=
    exists_actual_gap_critical_subsequence hmin hkap hd
  let K : Set ℝ := compactSpectrum E
  have hK : IsCompact K := isCompact_compactSpectrum hE hmin
  have hmK : 0 < volume.real K :=
    ENNReal.toReal_pos (compactSpectrum_measure_pos hE hmin hkap hkap1 hd).ne' hK.measure_lt_top.ne
  have hsolve (f : C(K,ℝ)) (a b : ℝ) (hab : a ≤ b) (hf : ∀x,f x∈Icc a b) :
      ∃W : BoundedDirichletInfinityWitness K f, ∀z,W.extension z∈Icc a b := by
    obtain ⟨H,hHc,hHb,hHh,htrace,L,hL⟩ :=
      exists_actual_range_preserving_compact_dirichlet enum D labels ha hb hE hmin hU hkap hkap1 hd
        f hab hf
    have hbound (z : ℂ) : |H z| ≤ |a|+|b| := by
      rw [abs_le]
      have h := hHb z
      constructor <;> linarith [h.1,h.2,neg_abs_le a,le_abs_self b,abs_nonneg a,abs_nonneg b]
    exact ⟨⟨H,hHc,⟨|a|+|b|,hbound⟩,hHh,htrace,L,hL⟩,hHb⟩
  obtain ⟨A,hA,hdom⟩ := actual_harmonic_measure_test_domination hK hmK (originalKelvinGreen D)
    (continuous_originalKelvinGreen enum D labels ha hb hE hmin hU hkap hkap1 hd)
    (harmonicOnNhd_originalKelvinGreen enum D labels ha hb hE hmin hU hkap hkap1 hd)
    (fun z hz => originalKelvinGreen_pos enum D labels ha hb hE hmin hU hkap hkap1 hd hz)
    (fun z hz => originalKelvinGreen_zero_on_carrier enum D labels ha hb hmin hz)
    hsolve mu hmu
  exact ⟨A,hA,hdom⟩

theorem exists_actual_original_harmonic_test_domination {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
    (hden : ∀x ∈ E, ∀r : ℝ, 0 < r →
      ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r))) :
    ∃mu : Measure (compactSpectrum E), IsHarmonicMeasureAtInfinity (compactSpectrum E) mu ∧
      ∃A : ℝ, 1 ≤ A ∧ HasBallTestDomination (compactSpectrum E) (mu.map Subtype.val) A := by
  obtain ⟨mu,hmu⟩ := exists_actual_homogeneous_harmonic_measure hE hmin hU hk hden
  exact ⟨mu,hmu,actual_original_harmonic_test_domination hE hmin hU hk hden mu hmu⟩

#print axioms actual_original_harmonic_test_domination
#print axioms exists_actual_original_harmonic_test_domination

end Cantor.InverseSpectral.DirectCauchy
