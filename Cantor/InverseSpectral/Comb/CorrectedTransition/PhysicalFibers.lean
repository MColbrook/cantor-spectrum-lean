module

public import Cantor.InverseSpectral.Comb.CorrectedTransition.OrdinaryFiber

/-! # Exact real-coordinate fibers of the actual finite spectral map

The generic constructed slit fibers have zero-height endpoints and
strictly positive height in their interiors. The actual two physical
gap endpoints have the same slit coordinate and zero height, so they
are exactly those two fiber endpoints. This derives the identity used
for corrected boundary endpoint limits.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Comb
open scoped Topology

variable {N : ℕ} (G : FiniteGapData N)

theorem tendsto_finiteExtension_cobounded_closed :
    Tendsto G.finiteQuasimomentumExtension (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im})
      (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  apply Filter.tendsto_atTop.mpr
  intro R
  obtain ⟨S,hS⟩ := G.finiteExtension_norm_proper R
  rw [eventually_inf_principal]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop S] with z hz hzclosed
  exact hS z hzclosed hz

theorem monotone_finiteExtension_real_boundary :
    Monotone (fun x : ℝ => (G.finiteQuasimomentumExtension (x:ℂ)).re) := by
  exact G.finiteCombData.monotone_re_real_boundary G.continuousOn_finiteQuasimomentumExtension
    (fun z hz => (G.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt)
    G.finiteQuasimomentumExtension_bijOn G.tendsto_finiteExtension_div_sqrt

theorem finiteExtension_real_fiber (j : Fin N) (x : ℝ) :
    (G.finiteQuasimomentumExtension (x:ℂ)).re = G.finiteSlitBase j ↔
      x ∈ Icc (G.left j) (G.right j) := by
  have hFd : DifferentiableOn ℂ G.finiteQuasimomentumExtension upperHalfPlaneSet :=
    fun z hz => (G.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt
  obtain ⟨P⟩ := G.finiteCombData.exists_slit_prevertices G.continuousOn_finiteQuasimomentumExtension
    hFd G.finiteQuasimomentumExtension_bijOn G.finiteQuasimomentumExtension_zero
    G.tendsto_finiteExtension_cobounded_closed G.tendsto_finiteExtension_div_sqrt G.finiteSlitHeight_pos
  have hleft : G.left j ∈ Icc (P.left j) (P.right j) := by
    apply (P.fiber j _).mp
    rw [G.finiteQuasimomentumExtension_ofReal,G.finiteBoundary_left]
    rfl
  have hright : G.right j ∈ Icc (P.left j) (P.right j) := by
    apply (P.fiber j _).mp
    rw [G.finiteQuasimomentumExtension_ofReal,G.finiteBoundary_right]
    rfl
  have hlimzero : (G.finiteQuasimomentumExtension (G.left j:ℂ)).im = 0 := by
    rw [G.finiteQuasimomentumExtension_ofReal,G.finiteBoundary_left,Complex.ofReal_im]
  have hrimzero : (G.finiteQuasimomentumExtension (G.right j:ℂ)).im = 0 := by
    rw [G.finiteQuasimomentumExtension_ofReal,G.finiteBoundary_right,Complex.ofReal_im]
  have hlend : G.left j = P.left j ∨ G.left j = P.right j := by
    by_cases h : G.left j = P.left j
    · exact Or.inl h
    · right
      by_contra h'
      exact (P.interior_im_pos j (G.left j)
        ⟨lt_of_le_of_ne hleft.1 (Ne.symm h),lt_of_le_of_ne hleft.2 h'⟩).ne' hlimzero
  have hrend : G.right j = P.left j ∨ G.right j = P.right j := by
    by_cases h : G.right j = P.left j
    · exact Or.inl h
    · right
      by_contra h'
      exact (P.interior_im_pos j (G.right j)
        ⟨lt_of_le_of_ne hright.1 (Ne.symm h),lt_of_le_of_ne hright.2 h'⟩).ne' hrimzero
  have hends : P.left j = G.left j ∧ P.right j = G.right j := by
    rcases hlend with hl | hl <;> rcases hrend with hr | hr
    all_goals constructor <;> linarith [G.width_pos j,P.width_pos j]
  simpa only [hends.1,hends.2,finiteCombData] using P.fiber j x

#print axioms tendsto_finiteExtension_cobounded_closed
#print axioms monotone_finiteExtension_real_boundary
#print axioms finiteExtension_real_fiber

end Cantor.InverseSpectral.Realization.FiniteGapData
