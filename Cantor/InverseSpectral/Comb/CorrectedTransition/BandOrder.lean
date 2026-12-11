module

public import Cantor.InverseSpectral.Comb.CorrectedTransition.BandExtension
public import Cantor.InverseSpectral.Comb.CorrectedTransition.TwoSidedInverse

/-! # Exact order and ordinary inverse continuity on physical bands -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Comb
open scoped Topology

variable {N : ℕ} (G : FiniteGapData N)

theorem finiteExtension_im_zero_real_band {a b : ℝ}
    (hband : ∀ x ∈ Ioo a b, 0 < x ∧ ∀ j, x < G.left j ∨ G.right j < x)
    {x : ℝ} (hx : x ∈ Ioo a b) : (G.finiteQuasimomentumExtension (x:ℂ)).im = 0 := by
  rw [G.finiteQuasimomentumExtension_ofReal]
  obtain ⟨r,hr,hval⟩ := G.finiteBoundary_band_value (hband x hx).1.le (by
    intro j hj
    rcases (hband x hx).2 j with h | h <;> linarith [hj.1,hj.2])
  simp only [hval,Complex.ofReal_im]

theorem strictMonoOn_finite_real_band {a b : ℝ}
    (hband : ∀ x ∈ Ioo a b, 0 < x ∧ ∀ j, x < G.left j ∨ G.right j < x) :
    StrictMonoOn (fun x : ℝ => (G.finiteQuasimomentumExtension (x:ℂ)).re) (Icc a b) := by
  intro x hx y hy hxy
  by_contra hn
  have heq : (G.finiteQuasimomentumExtension (x:ℂ)).re =
      (G.finiteQuasimomentumExtension (y:ℂ)).re :=
    le_antisymm (G.monotone_finiteExtension_real_boundary hxy.le) (le_of_not_gt hn)
  let c : ℝ := (x+y)/2
  have hc : c ∈ Ioo x y := ⟨by dsimp [c];linarith,by dsimp [c];linarith⟩
  have hcband : c ∈ Ioo a b := ⟨hx.1.trans_lt hc.1,hc.2.trans_le hy.2⟩
  have hline : ∀ t ∈ Ioo x y, (G.finiteQuasimomentumExtension (t:ℂ)).re =
      (G.finiteQuasimomentumExtension (x:ℂ)).re := by
    intro t ht
    have hl := G.monotone_finiteExtension_real_boundary ht.1.le
    have hh := G.monotone_finiteExtension_real_boundary ht.2.le
    change (G.finiteQuasimomentumExtension (x:ℂ)).re ≤ (G.finiteQuasimomentumExtension (t:ℂ)).re at hl
    change (G.finiteQuasimomentumExtension (t:ℂ)).re ≤ (G.finiteQuasimomentumExtension (y:ℂ)).re at hh
    rw [← heq] at hh
    exact le_antisymm hh hl
  exact boundary_plateau_excludes_imaginary_zero G.continuousOn_finiteQuasimomentumExtension
    (fun z hz => (G.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (G.finiteQuasimomentumExtension_bijOn.mapsTo hz).2.1) hline hc
    (G.finiteExtension_im_zero_real_band hband hcband)

theorem no_retained_base_in_real_band {M : ℕ} (K : FiniteGapData M)
    (hbase : ∀ k, ∃ j, K.finiteSlitBase k = G.finiteSlitBase j)
    {a b : ℝ} (hab : a < b)
    (hband : ∀ x ∈ Ioo a b, 0 < x ∧ ∀ j, x < G.left j ∨ G.right j < x)
    {u : ℝ} (hu : u ∈ Ioo (G.finiteQuasimomentumExtension (a:ℂ)).re
      (G.finiteQuasimomentumExtension (b:ℂ)).re) : ∀ k, u ≠ K.finiteSlitBase k := by
  intro k huk
  have hcont : ContinuousOn (fun x : ℝ => (G.finiteQuasimomentumExtension (x:ℂ)).re) (Icc a b) :=
    (Complex.continuous_re.comp (Data.continuous_real_boundary G.continuousOn_finiteQuasimomentumExtension)).continuousOn
  obtain ⟨x,hx,hxu⟩ := intermediate_value_Icc hab.le hcont (Ioo_subset_Icc_self hu)
  change (G.finiteQuasimomentumExtension (x:ℂ)).re = u at hxu
  have hxa : a < x := by
    apply lt_of_le_of_ne hx.1
    intro heq
    have h := hu.1
    rw [heq,hxu] at h
    exact lt_irrefl _ h
  have hxb : x < b := by
    apply lt_of_le_of_ne hx.2
    intro heq
    have h := hu.2
    rw [← heq,hxu] at h
    exact lt_irrefl _ h
  obtain ⟨j,hj⟩ := hbase k
  have hxfiber := (G.finiteExtension_real_fiber j x).mp (hxu.trans (huk.trans hj))
  rcases (hband x ⟨hxa,hxb⟩).2 j with h | h <;> linarith [hxfiber.1,hxfiber.2]

#print axioms finiteExtension_im_zero_real_band
#print axioms strictMonoOn_finite_real_band
#print axioms no_retained_base_in_real_band

end Cantor.InverseSpectral.Realization.FiniteGapData
