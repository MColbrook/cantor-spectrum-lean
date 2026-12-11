module

public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasureLocalTests

/-! # Original hypotheses give the actual uniform localized measure tests

Actual Green and Dirichlet constructions discharge the potential and
solver inputs. Any actual point and infinity harmonic measures satisfy
the same localized comparison, with a universal centre/scale/point
constant and without an added absolute-continuity or ratio premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology CompactlySupported

theorem actual_original_harmonic_measure_local_test_comparison {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
    (hden : ∀x ∈ E, ∀r : ℝ, 0 < r →
      ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
    (mu : Measure (compactSpectrum E)) (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (nu : ℂ → Measure (compactSpectrum E))
    (hnu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (nu p)) :
    ∃A : ℝ, 1 ≤ A ∧ ∀c r : ℝ, 0 < r → ∀z : ℂ, 2 ≤ ‖z‖ →
      ∀f g : C_c(ℝ,ℝ), (∀t,0 ≤ f t) → (∀t,0 ≤ g t) →
      tsupport f ⊆ ball c r → tsupport g ⊆ ball c r →
        (∫t,f t∂(nu (denjoySimilarity c (2*r) z)).map Subtype.val)*(∫t,g t∂mu.map Subtype.val) ≤
          A*(∫t,f t∂mu.map Subtype.val)*(∫t,g t∂(nu (denjoySimilarity c (2*r) z)).map Subtype.val) := by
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
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hmK : 0 < volume.real K :=
    ENNReal.toReal_pos (compactSpectrum_measure_pos hE hmin hkap hkap1 hd).ne' hK.measure_lt_top.ne
  have hpositive (f : C(K,ℝ)) (hf : ∀x,0 ≤ f x) :
      ∃W : BoundedDirichletInfinityWitness K f, ∀z,0 ≤ W.extension z := by
    obtain ⟨H,hHc,hHb,hHh,htrace,L,hL⟩ :=
      exists_actual_nonnegative_compact_dirichlet enum D labels ha hb hE hmin hU hkap hkap1 hd f hf
    have hbound (z : ℂ) : |H z| ≤ ‖f‖ := by
      rw [abs_of_nonneg (hHb z).1]
      exact (hHb z).2
    exact ⟨⟨H,hHc,⟨‖f‖,hbound⟩,hHh,htrace,L,hL⟩,fun z => (hHb z).1⟩
  exact actual_harmonic_measure_local_test_comparison hK hmK (compactSpectrum_subset_unit_interval hmin)
    (originalKelvinGreen D)
    (continuous_originalKelvinGreen enum D labels ha hb hE hmin hU hkap hkap1 hd)
    (harmonicOnNhd_originalKelvinGreen enum D labels ha hb hE hmin hU hkap hkap1 hd)
    (fun z hz => originalKelvinGreen_pos enum D labels ha hb hE hmin hU hkap hkap1 hd hz)
    (fun z hz => originalKelvinGreen_zero_on_carrier enum D labels ha hb hmin hz)
    hpositive mu hmu nu hnu

#print axioms actual_original_harmonic_measure_local_test_comparison

end Cantor.InverseSpectral.DirectCauchy
