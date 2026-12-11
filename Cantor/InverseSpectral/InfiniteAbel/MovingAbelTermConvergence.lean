module

public import Cantor.InverseSpectral.InfiniteAbel.MovingNodeConvergence
public import Cantor.InverseSpectral.InfiniteAbel.AbelSeriesConvergence

/-! # Genuine supremum-norm convergence of Abel terms with moving endpoints

The actual cosine-node evaluations converge uniformly on the complete
divisor circle. Their value at its origin is the moving lower-endpoint
value. The common two-sheet sign and half-difference then control the
entire BCF term on the product divisor torus. This handles both moving
gap endpoints, rather than substituting an original fixed interval.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set TauCeti InnerProductSpace
open scoped Topology BigOperators BoundedContinuousFunction

theorem norm_moving_offDiagonalTerm_sub_le
    (a b A B : ℕ → ℝ) (F omega : ℕ → ℂ → ℝ)
    (hF : ∀ k, Continuous (F k)) (hc : ∀ k, Continuous (omega k))
    (heF : ∀ k j, j ≠ k → F k (b j : ℂ) = F k (a j : ℂ))
    (he : ∀ k j, j ≠ k → omega k (B j : ℂ) = omega k (A j : ℂ))
    (k j : ℕ) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hbound : ∀ theta : Real.Angle,
      |F k (gapNode (a j) (b j) theta : ℂ) - omega k (gapNode (A j) (B j) theta : ℂ)| ≤ epsilon) :
    ‖offDiagonalTerm a b F hF heF k j - offDiagonalTerm A B omega hc he k j‖ ≤ epsilon := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro theta
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let t : ℝ := AddCircle.equivIco (2 * Real.pi) 0 (theta j)
  change |signedGapPath (a j) (b j) (offDiagonalGapFunction a F k j) t -
    signedGapPath (A j) (B j) (offDiagonalGapFunction A omega k j) t| ≤ epsilon
  by_cases hj : j = k
  · simpa only [signedGapPath, offDiagonalGapFunction, ite_eq_left hj, neg_zero, ite_self,
      sub_zero, abs_zero] using hepsilon
  · have hx : |F k (realGapNode (a j) (b j) t : ℂ) -
        omega k (realGapNode (A j) (B j) t : ℂ)| ≤ epsilon := by
      simpa only [gapNode, realGapNode, Real.Angle.cos_coe] using hbound (t : Real.Angle)
    have ha : |F k (a j : ℂ) - omega k (A j : ℂ)| ≤ epsilon := by
      simpa only [gapNode_zero] using hbound 0
    have hx' := abs_le.mp hx
    have ha' := abs_le.mp ha
    simp only [signedGapPath, offDiagonalGapFunction, ite_eq_right hj]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith [hx'.1, hx'.2, ha'.1, ha'.2]

theorem tendsto_moving_offDiagonalTerm
    (a b : ℕ → ℕ → ℝ) (A B : ℕ → ℝ) (F : ℕ → ℕ → ℂ → ℝ) (omega : ℕ → ℂ → ℝ)
    (hF : ∀ n k, Continuous (F n k)) (hc : ∀ k, Continuous (omega k))
    (heF : ∀ n k j, j ≠ k → F n k (b n j : ℂ) = F n k (a n j : ℂ))
    (he : ∀ k j, j ≠ k → omega k (B j : ℂ) = omega k (A j : ℂ))
    (k j : ℕ) (ha : Tendsto (fun n => a n j) atTop (𝓝 (A j)))
    (hb : Tendsto (fun n => b n j) atTop (𝓝 (B j)))
    (hconv : TendstoLocallyUniformly (fun n => F n k) (omega k) atTop) :
    Tendsto (fun n => offDiagonalTerm (a n) (b n) (F n) (hF n) (heF n) k j) atTop
      (𝓝 (offDiagonalTerm A B omega hc he k j)) := by
  have hnode := tendstoUniformly_moving_gapNode_evaluation (hc k) hconv ha hb
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  filter_upwards [Metric.tendstoUniformly_iff.mp hnode (epsilon/2) (half_pos hepsilon)] with n hn
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (norm_moving_offDiagonalTerm_sub_le (a n) (b n) A B (F n) omega
    (hF n) hc (heF n) he k j (half_pos hepsilon).le ?_) (by linarith : epsilon/2 < epsilon)
  intro theta
  rw [abs_sub_comm]
  exact (by simpa only [Real.dist_eq] using hn theta :
    |omega k (gapNode (A j) (B j) theta : ℂ) - F n k (gapNode (a n j) (b n j) theta : ℂ)| < epsilon/2).le

#print axioms norm_moving_offDiagonalTerm_sub_le
#print axioms tendsto_moving_offDiagonalTerm

end Cantor.InverseSpectral.InfiniteAbel
