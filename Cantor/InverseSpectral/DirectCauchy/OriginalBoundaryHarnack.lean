module

public import Cantor.InverseSpectral.DirectCauchy.ScaledBoundaryHarnack
public import Cantor.InverseSpectral.Realization.GapExhaustion

/-! # The original homogeneous spectrum supplies the full scaled boundary ratio

Only the original spectral-set assumptions appear in this application.
The genuine finite prefixes construct the compact Green potential; its
proved continuity, harmonicity, strict positivity and zero carrier values
discharge every barrier input of the all-centres, all-scales comparison.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel

theorem exists_original_compact_scaled_boundary_harnack {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
    (hden : ∀x ∈ E, ∀r : ℝ, 0 < r →
      ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r))) :
    ∃C : ℝ, 1 ≤ C ∧ ∀c R : ℝ, 0 < R → ∀u v : ℂ → ℝ,
      IsLocalDenjoyFunction (compactSpectrum E) c (R*32) u →
      IsLocalDenjoyFunction (compactSpectrum E) c (R*32) v →
      ∀p ∈ closedBall (c : ℂ) (R/8),
        u p*v (denjoySimilarity c R (2*I)) ≤ C*u (denjoySimilarity c R (2*I))*v p := by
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
  obtain ⟨C,hC,hbound⟩ := exists_uniform_scaled_denjoy_boundary_harnack
  exact ⟨C,hC,hbound (compactSpectrum E) (isClosed_compactSpectrum hE hmin) (originalKelvinGreen D)
    (continuous_originalKelvinGreen enum D labels ha hb hE hmin hU hkap hkap1 hd)
    (harmonicOnNhd_originalKelvinGreen enum D labels ha hb hE hmin hU hkap hkap1 hd)
    (fun z hz => originalKelvinGreen_pos enum D labels ha hb hE hmin hU hkap hkap1 hd hz)
    (fun z hz => originalKelvinGreen_zero_on_carrier enum D labels ha hb hmin hz)⟩

#print axioms exists_original_compact_scaled_boundary_harnack

end Cantor.InverseSpectral.DirectCauchy
