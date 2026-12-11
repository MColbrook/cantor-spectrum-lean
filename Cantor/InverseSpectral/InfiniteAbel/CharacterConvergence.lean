module

public import Cantor.InverseSpectral.InfiniteAbel.PrefixAbelConvergence

/-! # Genuine uniform convergence of the diagonal character winding

The quotient norm is bounded by the real norm. The two diagonal paths
have the same integer winding, so their difference is controlled by the
uniform harmonic-function difference on the closed physical gap. The
estimate includes the endpoints and both divisor semicircles.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set
open scoped Topology BigOperators BoundedContinuousFunction

theorem character_dist_coe_le (x y : ℝ) :
    dist (x : AddCircle (1 : ℝ)) (y : AddCircle (1 : ℝ)) ≤ |x-y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

theorem gapCircleContribution_dist_le {a b : ℝ} (hab : a ≤ b) (f g : ℝ → ℝ)
    (winding : ℤ) {epsilon : ℝ}
    (hbound : ∀ x ∈ Icc a b, |f x-g x| ≤ epsilon) (theta : Real.Angle) :
    dist (gapCircleContribution a b f winding theta)
      (gapCircleContribution a b g winding theta) ≤ epsilon := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let t : ℝ := AddCircle.equivIco (2 * Real.pi) 0 theta
  have ht : t ∈ Ico 0 (2 * Real.pi) := by
    simpa only [zero_add] using (AddCircle.equivIco (2 * Real.pi) 0 theta).property
  have htheta : (t : Real.Angle) = theta := AddCircle.coe_equivIco
  rw [← htheta, gapCircleContribution_coe ht, gapCircleContribution_coe ht]
  apply (character_dist_coe_le _ _).trans
  have hx := abs_le.mp (hbound (realGapNode a b t) (realGapNode_mem_Icc hab t))
  have ha := abs_le.mp (hbound a ⟨le_rfl, hab⟩)
  simp only [normalizedGapPath]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith [hx.1, hx.2, ha.1, ha.2]

theorem tendstoUniformly_gapCircleContribution {a b : ℝ} (hab : a ≤ b)
    (F : ℕ → ℂ → ℝ) (omega : ℂ → ℝ) (winding : ℤ)
    (hconv : TendstoUniformlyOn F omega atTop (Complex.ofReal '' Icc a b)) :
    TendstoUniformly (fun n (theta : Real.Angle) =>
      gapCircleContribution a b (fun x => F n (x : ℂ)) winding theta)
      (fun theta => gapCircleContribution a b (fun x => omega (x : ℂ)) winding theta) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro epsilon hepsilon
  have hsmall := Metric.tendstoUniformlyOn_iff.mp hconv (epsilon/2) (half_pos hepsilon)
  filter_upwards [hsmall] with n hn theta
  have hbound : ∀ x ∈ Icc a b, |F n (x : ℂ) - omega (x : ℂ)| ≤ epsilon/2 := by
    intro x hx
    rw [abs_sub_comm]
    exact (by simpa only [Real.dist_eq] using hn (x : ℂ) ⟨x, hx, rfl⟩ :
      |omega (x : ℂ) - F n (x : ℂ)| < epsilon/2).le
  rw [dist_comm]
  exact (gapCircleContribution_dist_le hab _ _ winding hbound theta).trans_lt (by linarith)

#print axioms character_dist_coe_le
#print axioms gapCircleContribution_dist_le
#print axioms tendstoUniformly_gapCircleContribution

end Cantor.InverseSpectral.InfiniteAbel
