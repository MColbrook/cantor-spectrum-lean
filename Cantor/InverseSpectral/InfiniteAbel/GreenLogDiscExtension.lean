module

public import Cantor.InverseSpectral.InfiniteAbel.AnalyticRealPartRigidity
public import Cantor.InverseSpectral.InfiniteAbel.NegativeBaseGreenLog

/-! # Exact local Green logarithm continuation across a real gap

Actual harmonic conjugation on the full disc is normalized to an actual
upper-half-disc value. Real-part rigidity identifies it on the whole
connected overlap with the original analytic logarithm, not only its
exponential. This is the branch matching needed for normally convergent
logarithm tails across the actual gaps.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti UpperHalfPlane
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem exists_matching_disc_greenLog {G : ℂ→ℝ} {a : ℂ} {r : ℝ} {L : ℂ→ℂ}
    (hG : HarmonicOnNhd G (ball a r))
    (hL : AnalyticOnNhd ℂ L (ball a r∩upperHalfPlaneSet))
    (hRe : ∀z∈ball a r∩upperHalfPlaneSet,(L z).re= -G z)
    {z0 : ℂ} (hz0 : z0∈ball a r∩upperHalfPlaneSet) :
    ∃A : ℂ→ℂ,AnalyticOnNhd ℂ A (ball a r) ∧
      (∀z∈ball a r,(A z).re= -G z) ∧ A z0=L z0 ∧
      EqOn A L (ball a r∩upperHalfPlaneSet) := by
  obtain ⟨B,hB,hBr⟩ := hG.neg.exists_analyticOnNhd_ball_re_eq
  let A : ℂ→ℂ := fun z=>B z-B z0+L z0
  have hA : AnalyticOnNhd ℂ A (ball a r) := (hB.sub analyticOnNhd_const).add analyticOnNhd_const
  have hAr : ∀z∈ball a r,(A z).re= -G z := by
    intro z hz
    change (B z-B z0+L z0).re= -G z
    simp only [add_re,sub_re]
    have hzB : (B z).re= -G z := hBr hz
    have hz0B : (B z0).re= -G z0 := hBr hz0.1
    rw [hzB,hz0B,hRe z0 hz0]
    ring
  have hA0 : A z0=L z0 := by simp only [A,sub_self,zero_add]
  refine ⟨A,hA,hAr,hA0,?_⟩
  apply analytic_eqOn_of_re_eq_and_base_eq (isOpen_ball.inter isOpen_upperHalfPlaneSet)
    (((convex_ball a r).inter (convex_halfSpace_im_gt 0)).isPreconnected)
    (hA.differentiableOn.mono inter_subset_left) hL.differentiableOn ?_ hz0 hA0
  intro z hz
  rw [hAr z hz.1,hRe z hz]

#print axioms exists_matching_disc_greenLog

end Cantor.InverseSpectral.InfiniteAbel
