module

public import Cantor.InverseSpectral.InfiniteAbel.DiscGreenLogBound

/-! # A common upper value controls a whole gap neighbourhood

The actual upper centre can be chosen a quarter-radius above the real
gap point. An interior disc of half the original radius contains the
desired eighth-radius neighbourhood. The checked Herglotz estimate
then gives the exact universal factor eight.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open scoped Topology

theorem disc_norm_le_eight_upper_value {L : ℂ→ℂ} {a z0 z : ℂ} {R : ℝ}
    (hR : 0<R) (hL : AnalyticOnNhd ℂ L (ball a R))
    (hre : ∀w∈ball a R,(L w).re≤0) (hz0 : ‖z0-a‖≤R/4) (hz : ‖z-a‖≤R/8) :
    ‖L z‖≤8*‖L z0‖ := by
  have hsub : ball z0 (R/2)⊆ball a R := by
    intro w hw
    rw [mem_ball,dist_eq_norm] at hw ⊢
    have hbound := norm_sub_le_norm_sub_add_norm_sub w z0 a
    linarith
  have hdist : ‖z-z0‖≤(3/4 : ℝ)*(R/2) := by
    have hbound := norm_sub_le_norm_sub_add_norm_sub z a z0
    have hSym : ‖a-z0‖=‖z0-a‖ := norm_sub_rev _ _
    rw [hSym] at hbound
    linarith
  have hb := negative_real_disc_norm_le_center (by linarith : 0<R/2) (hL.mono hsub)
    (fun w hw=>hre w (hsub hw)) (by norm_num : (0 : ℝ)≤3/4) (by norm_num : (3/4 : ℝ)<1) hdist
  norm_num at hb ⊢
  exact hb

#print axioms disc_norm_le_eight_upper_value

end Cantor.InverseSpectral.InfiniteAbel
