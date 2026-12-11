module

public import Cantor.InverseSpectral.InfiniteAbel.GreenBranchRigidity
public import TauCeti.Analysis.Complex.BranchLogRoot

/-! # Exact matching of analytic logarithms from real parts

The maximum-modulus principle makes the exponential of their difference
constant. Canonical uniqueness of continuous exponential lifts then
removes the integer ambiguity using their actual common base value.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set TauCeti
open scoped Topology

theorem analytic_eqOn_of_re_eq_and_base_eq {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) {L M : ℂ→ℂ} (hL : DifferentiableOn ℂ L U)
    (hM : DifferentiableOn ℂ M U) (hre : ∀z∈U,(L z).re=(M z).re)
    {z0 : ℂ} (hz0 : z0∈U) (h0 : L z0=M z0) : EqOn L M U := by
  let F : ℂ→ℂ := fun z=>Complex.exp (L z-M z)
  have hF : DifferentiableOn ℂ F U := (hL.sub hM).cexp
  have hn : ∀z∈U,‖F z‖=1 := by
    intro z hz
    change ‖Complex.exp (L z-M z)‖=1
    rw [Complex.norm_exp,sub_re,hre z hz,sub_self,Real.exp_zero]
  have hmax : IsMaxOn (norm ∘ F) U z0 := by
    intro z hz
    change ‖F z‖≤‖F z0‖
    rw [hn z hz,hn z0 hz0]
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hc hU hF hz0 hmax
  have he : EqOn (Complex.exp ∘ L) (Complex.exp ∘ M) U := by
    intro z hz
    have h := hconst hz
    change Complex.exp (L z-M z)=Complex.exp (L z0-M z0) at h
    rw [h0,sub_self,Complex.exp_zero,Complex.exp_sub] at h
    exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp h
  exact hL.continuousOn.eqOn_of_eqOn_exp_comp hM.continuousOn hc he hz0 h0

#print axioms analytic_eqOn_of_re_eq_and_base_eq

end Cantor.InverseSpectral.InfiniteAbel
