module

public import Cantor.InverseSpectral.DirectCauchy.DenjoyGreenAnnulus

/-! # Actual local Green bounds away from the reference poles

The logarithmic boundary datum is bounded by the containing disk radius.
The genuine Perron comparison bounds its correction. At positive distance
from both reference poles, this gives a universal paired Green bound.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Metric Set TauCeti InnerProductSpace
open Cantor.Operators Cantor.InverseSpectral.Realization.Boundary

theorem reference_poles_mem_denjoyBall (K : Set ℝ) (hK : IsClosed K) :
    (2 : ℂ)*I ∈ denjoyBallDomain K hK 8 ∧ (-2 : ℂ)*I ∈ denjoyBallDomain K hK 8 := by
  constructor
  · refine ⟨?_,?_⟩
    · rw [mem_ball_zero_iff]; norm_num [norm_mul]
    · intro h; have h0 := h.1; norm_num at h0
  · refine ⟨?_,?_⟩
    · rw [mem_ball_zero_iff]; norm_num [norm_mul]
    · intro h; have h0 := h.1; norm_num at h0

theorem local_perronPoleLog_le_ten {K : Set ℝ} (hK : IsClosed K)
    {q : ℂ} (hq : q ∈ denjoyBallDomain K hK 8) (hqn : ‖q‖ ≤ 2)
    {z : ℂ} (hz : z ∈ closure (denjoyBallDomain K hK 8 : Set ℂ)) :
    perronSolution (denjoyBallDomain K hK 8) (poleLog q) z ≤ 10 := by
  let Ω := denjoyBallDomain K hK 8
  have hb : IsBounded (Ω : Set ℂ) := isBounded_ball.subset sdiff_subset
  apply perronSolution_le Ω.isOpen hb
    (perronFamily_nonempty (isBounded_poleLog_frontier Ω.isOpen hb hq).bddBelow) _ hz
  intro ξ hξ
  have hξn : ‖ξ‖ ≤ 8 := by
    have hc := frontier_subset_closure hξ
    rw [closure_denjoyBallDomain K hK (by norm_num),mem_closedBall_zero_iff] at hc
    exact hc
  have hn : ‖ξ-q‖ ≤ 10 := (norm_sub_le ξ q).trans (by linarith)
  exact (Real.log_le_self (norm_nonneg (ξ-q))).trans hn

theorem local_perronGreen_le_of_dist {K : Set ℝ} (hK : IsClosed K)
    {q : ℂ} (hq : q ∈ denjoyBallDomain K hK 8) (hqn : ‖q‖ ≤ 2)
    {z : ℂ} (hz : z ∈ closure (denjoyBallDomain K hK 8 : Set ℂ))
    (hd : (1/4 : ℝ) ≤ dist z q) :
    perronGreen (denjoyBallDomain K hK 8) q z ≤ 10+|Real.log (1/4)| := by
  have hc := local_perronPoleLog_le_ten hK hq hqn hz
  have hnorm : (1/4 : ℝ) ≤ ‖z-q‖ := by simpa only [dist_eq_norm] using hd
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 1/4) hnorm
  change perronSolution (denjoyBallDomain K hK 8) (poleLog q) z-Real.log ‖z-q‖ ≤ _
  linarith [neg_le_abs (Real.log (1/4))]

def localGreenPairBound : ℝ := 2*(10+|Real.log (1/4)|)

theorem one_le_localGreenPairBound : 1 ≤ localGreenPairBound := by
  dsimp only [localGreenPairBound]
  linarith [abs_nonneg (Real.log (1/4))]

theorem local_green_pair_le {K : Set ℝ} (hK : IsClosed K)
    {z : ℂ} (hz : z ∈ closure (denjoyBallDomain K hK 8 : Set ℂ))
    (hd : (1/4 : ℝ) ≤ dist z (2*I)) (hd' : (1/4 : ℝ) ≤ dist z (-2*I)) :
    perronGreen (denjoyBallDomain K hK 8) (2*I) z+
      perronGreen (denjoyBallDomain K hK 8) (-2*I) z ≤ localGreenPairBound := by
  have hq := reference_poles_mem_denjoyBall K hK
  have h := local_perronGreen_le_of_dist hK hq.1 (by norm_num [norm_mul]) hz hd
  have h' := local_perronGreen_le_of_dist hK hq.2 (by norm_num [norm_mul]) hz hd'
  dsimp only [localGreenPairBound]
  linarith

#print axioms reference_poles_mem_denjoyBall
#print axioms local_perronPoleLog_le_ten
#print axioms local_perronGreen_le_of_dist
#print axioms one_le_localGreenPairBound
#print axioms local_green_pair_le

end Cantor.InverseSpectral.DirectCauchy
