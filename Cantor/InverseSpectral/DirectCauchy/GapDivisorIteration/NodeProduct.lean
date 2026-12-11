module

public import Cantor.InverseSpectral.DirectCauchy.GapDivisorIteration.NodeBase
public import Cantor.InverseSpectral.DirectCauchy.GapDivisorIteration.NodeTail

/-! # Exact separation of one divisor factor, retaining its removable zero -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Set TauCeti
open scoped Topology BigOperators

theorem multipliable_gapTailFactor {c x : ℕ→ℝ}
    (hs : Summable (fun n => |c n-x n|)) (k : ℕ) {z : ℂ} (hz : z.im≠0) :
    Multipliable (fun n => gapTailFactor c x k n z) := by
  have hnorm (n : ℕ) : ‖gapTailFactor c x k n z-1‖≤|c n-x n| * |z.im|⁻¹ := by
    apply gapTailFactor_norm_sub_one_le c x k n (abs_pos.mpr hz)
    intro hn
    simpa only [sub_im,ofReal_im,sub_zero] using Complex.abs_im_le_norm (z-(c n:ℂ))
  have hsum : Summable (fun n => ‖gapTailFactor c x k n z-1‖) :=
    (hs.mul_right |z.im|⁻¹).of_nonneg_of_le (fun n => norm_nonneg _) hnorm
  have hp := multipliable_one_add_of_summable hsum
  apply hp.congr
  intro n
  ring

theorem divisor_product_split_one {c x : ℕ→ℝ}
    (hs : Summable (fun n => |c n-x n|)) (k : ℕ) {z : ℂ} (hz : z.im≠0) :
    (∏'n,(z-(x n:ℂ))/(z-(c n:ℂ)))=
      ((z-(x k:ℂ))/(z-(c k:ℂ)))*gapTailProduct c x k z := by
  classical
  have hp := hasProd_ite_eq k ((z-(x k:ℂ))/(z-(c k:ℂ)))
  have ht := (multipliable_gapTailFactor hs k hz).hasProd
  have h := hp.mul ht
  have hprod : HasProd (fun n => (z-(x n:ℂ))/(z-(c n:ℂ)))
      (((z-(x k:ℂ))/(z-(c k:ℂ)))*gapTailProduct c x k z) := by
    apply h.congr_fun
    intro n
    by_cases hn : n=k
    · subst n;simp only [gapTailFactor,ite_true,mul_one]
    · simp only [gapTailFactor,if_neg hn,one_mul]
  exact hprod.tprod_eq

theorem cauchy_divisor_product_eq_reduced {mu : Measure ℝ} {c x : ℕ→ℝ}
    (hs : Summable (fun n => |c n-x n|)) (k : ℕ)
    (hzero : resolventTransform mu (c k:ℂ)=0) {z : ℂ} (hz : z.im≠0) :
    (∏'n,(z-(x n:ℂ))/(z-(c n:ℂ)))*resolventTransform mu z=
      (z-(x k:ℂ))*dslope (resolventTransform mu) (c k:ℂ) z*gapTailProduct c x k z := by
  have hne : z-(c k:ℂ)≠0 := by
    intro heq
    have h := congrArg Complex.im heq
    exact hz (by simpa only [sub_im,ofReal_im,sub_zero,zero_im] using h)
  rw [divisor_product_split_one hs k hz,←mul_reduced_cauchy_zero hzero z]
  field_simp [hne]
  <;> ring

#print axioms multipliable_gapTailFactor
#print axioms divisor_product_split_one
#print axioms cauchy_divisor_product_eq_reduced

end Cantor.InverseSpectral.DirectCauchy
