module

public import Cantor.InverseSpectral.Comb.QuadrantDisplacement
public import Cantor.InverseSpectral.Realization.InfinitePickLimit

/-! # Genus-independent inverse bounds from the actual physical gap budget

Real displacement and imaginary expansion control both coordinates of
the square-root input. Squaring gives an actual spectral inverse bound
independent of the number and location of all physical gaps.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set Function UpperHalfPlane
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N) {G : ℝ}

theorem norm_pick_input_le_of_gap_budget
    (hG : (∑j : Fin N, (D.right j-D.left j)) ≤ G)
    {w : ℂ} (hre : 0 ≤ w.re) (him : 0 < w.im) :
    ‖w‖ ≤ 2*‖D.finitePickLift w‖+Real.sqrt G := by
  have hr := D.finitePickLift_re_displacement_lower hG hre him
  have hi := D.finitePickLift_im_ge him
  have hnorm := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_nonneg hre,abs_of_pos him] at hnorm
  linarith [(D.finitePickLift w).re_le_norm,(D.finitePickLift w).im_le_norm]

theorem norm_spectral_input_le_of_gap_budget
    (hG : (∑j : Fin N, (D.right j-D.left j)) ≤ G)
    {z : ℂ} (hz : 0 < z.im) :
    ‖z‖ ≤ (2*‖D.finiteQuasimomentumExtension z‖+Real.sqrt G)^2 := by
  let w := spectralPrincipalRoot z
  have hw := spectralPrincipalRoot_re_im_pos hz
  have hb := D.norm_pick_input_le_of_gap_budget hG hw.1.le hw.2
  have heq : D.finitePickLift w = D.finiteQuasimomentumExtension z := by
    rw [finitePickLift_spectralPrincipalRoot D hz,D.finiteQuasimomentumExtension_eq hz]
  rw [heq] at hb
  have hs : ‖w‖^2 = ‖z‖ := by
    rw [← norm_pow,spectralPrincipalRoot_sq (by intro h; simp [h] at hz)]
  have hpos : 0 ≤ 2*‖D.finiteQuasimomentumExtension z‖+Real.sqrt G :=
    add_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (Real.sqrt_nonneg G)
  nlinarith [norm_nonneg w]

theorem norm_actual_inverse_le_of_gap_budget
    (hG : (∑j : Fin N, (D.right j-D.left j)) ≤ G)
    {z : ℂ} (hz : z ∈ D.finiteCombData.domain) :
    ‖invFunOn D.finiteQuasimomentumExtension upperHalfPlaneSet z‖ ≤
      (2*‖z‖+Real.sqrt G)^2 := by
  have hw := D.finiteQuasimomentumExtension_bijOn.surjOn.mapsTo_invFunOn hz
  have h := D.norm_spectral_input_le_of_gap_budget hG hw
  rwa [D.finiteQuasimomentumExtension_bijOn.surjOn.rightInvOn_invFunOn hz] at h

#print axioms norm_pick_input_le_of_gap_budget
#print axioms norm_spectral_input_le_of_gap_budget
#print axioms norm_actual_inverse_le_of_gap_budget

end Cantor.InverseSpectral.Realization.FiniteGapData
