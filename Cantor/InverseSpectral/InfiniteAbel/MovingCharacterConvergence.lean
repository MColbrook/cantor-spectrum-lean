module

public import Cantor.InverseSpectral.InfiniteAbel.MovingAbelSeriesConvergence
public import Cantor.InverseSpectral.InfiniteAbel.CharacterConvergence

/-! # Genuine uniform convergence of the moving diagonal character winding

The two diagonal paths have the same literal integer winding. Uniform
convergence of the moving node evaluations therefore controls their
difference on both semicircles. The actual character quotient norm gives
uniform convergence on the entire identified divisor circle.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set TauCeti InnerProductSpace
open scoped Topology

theorem moving_gapCharacter_dist_le (a b A B : ℝ) (F omega : ℂ → ℝ) (winding : ℤ)
    {epsilon : ℝ}
    (hbound : ∀ theta : Real.Angle,
      |F (gapNode a b theta : ℂ) - omega (gapNode A B theta : ℂ)| ≤ epsilon)
    (theta : Real.Angle) :
    dist (gapCircleContribution a b (fun x => F (x : ℂ)) winding theta)
      (gapCircleContribution A B (fun x => omega (x : ℂ)) winding theta) ≤ epsilon := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let t : ℝ := AddCircle.equivIco (2 * Real.pi) 0 theta
  change dist (normalizedGapPath a b (fun x => F (x : ℂ)) winding t : AddCircle (1 : ℝ))
    (normalizedGapPath A B (fun x => omega (x : ℂ)) winding t : AddCircle (1 : ℝ)) ≤ epsilon
  apply (character_dist_coe_le _ _).trans
  have hx : |F (realGapNode a b t : ℂ) - omega (realGapNode A B t : ℂ)| ≤ epsilon := by
    simpa only [gapNode, realGapNode, Real.Angle.cos_coe] using hbound (t : Real.Angle)
  have ha : |F (a : ℂ) - omega (A : ℂ)| ≤ epsilon := by simpa only [gapNode_zero] using hbound 0
  have hx' := abs_le.mp hx
  have ha' := abs_le.mp ha
  simp only [normalizedGapPath]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith [hx'.1, hx'.2, ha'.1, ha'.2]

theorem tendstoUniformly_moving_gapCharacter {F : ℕ → ℂ → ℝ} {omega : ℂ → ℝ}
    (hc : Continuous omega) (hF : TendstoLocallyUniformly F omega atTop)
    {a b : ℕ → ℝ} {A B : ℝ} (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (winding : ℤ) :
    TendstoUniformly (fun n theta => gapCircleContribution (a n) (b n) (fun x => F n (x : ℂ)) winding theta)
      (fun theta => gapCircleContribution A B (fun x => omega (x : ℂ)) winding theta) atTop := by
  have hnode := tendstoUniformly_moving_gapNode_evaluation hc hF ha hb
  apply Metric.tendstoUniformly_iff.mpr
  intro epsilon hepsilon
  filter_upwards [Metric.tendstoUniformly_iff.mp hnode (epsilon/2) (half_pos hepsilon)] with n hn theta
  rw [dist_comm]
  apply (moving_gapCharacter_dist_le (a n) (b n) A B (F n) omega winding ?_ theta).trans_lt
    (by linarith : epsilon/2 < epsilon)
  intro alpha
  rw [abs_sub_comm]
  exact (by simpa only [Real.dist_eq] using hn alpha :
    |omega (gapNode A B alpha : ℂ) - F n (gapNode (a n) (b n) alpha : ℂ)| < epsilon/2).le

#print axioms moving_gapCharacter_dist_le
#print axioms tendstoUniformly_moving_gapCharacter

end Cantor.InverseSpectral.InfiniteAbel
