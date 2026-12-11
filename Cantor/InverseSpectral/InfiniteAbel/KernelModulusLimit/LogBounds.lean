module

public import Cantor.InverseSpectral.InfiniteAbel.FiniteKernelModulus
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Logarithmic control and one finite product exception

The logarithm estimate reuses Mathlib's real mean-value inequality on the
positive half-line. The product lemma keeps one arbitrary finite factor,
including a zero factor, outside the absolutely convergent exponential tail.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set
open scoped Topology BigOperators

theorem abs_log_sub_log_le_lower_bound {a b delta : ℝ}
    (hd : 0<delta) (ha : delta≤a) (hb : delta≤b) :
    |Real.log a-Real.log b|≤delta⁻¹*|a-b| := by
  have hder : ∀w∈Ici delta,HasDerivWithinAt Real.log w⁻¹ (Ici delta) w :=
    fun w hw=>(Real.hasDerivAt_log (ne_of_gt (hd.trans_le hw))).hasDerivWithinAt
  have hnorm : ∀w∈Ici delta,‖w⁻¹‖≤delta⁻¹ := by
    intro w hw
    rw [Real.norm_eq_abs,abs_inv,abs_of_pos (hd.trans_le hw)]
    exact inv_anti₀ hd hw
  simpa only [Real.norm_eq_abs] using
    (convex_Ici delta).norm_image_sub_le_of_norm_hasDerivWithin_le hder hnorm hb ha

theorem abs_log_norm_sub_log_norm_le {z : ℂ} {a b delta : ℝ}
    (hd : 0<delta) (ha : delta≤‖z-(a : ℂ)‖) (hb : delta≤‖z-(b : ℂ)‖) :
    |Real.log ‖z-(a : ℂ)‖-Real.log ‖z-(b : ℂ)‖|≤delta⁻¹*|a-b| := by
  have hnorm : |‖z-(a : ℂ)‖-‖z-(b : ℂ)‖|≤|a-b| := by
    have h := abs_norm_sub_norm_le (z-(a : ℂ)) (z-(b : ℂ))
    have heq : (z-(a : ℂ))-(z-(b : ℂ))=((b-a : ℝ) : ℂ) := by push_cast;ring
    simpa only [heq,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] using h
  exact (abs_log_sub_log_le_lower_bound hd ha hb).trans
    (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hd.le))

theorem abs_log_normalization_le {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    |Real.log ((a+1)/(b+1))|≤|a-b| := by
  have ha1 : 0<a+1 := by linarith
  have hb1 : 0<b+1 := by linarith
  rw [Real.log_div (ne_of_gt ha1) (ne_of_gt hb1)]
  simpa only [inv_one,one_mul,add_sub_add_right_eq_sub] using
    abs_log_sub_log_le_lower_bound (by norm_num : (0 : ℝ)<1) (by linarith : 1≤a+1)
      (by linarith : 1≤b+1)

theorem multipliable_of_exp_except_one {f L : ℕ→ℝ} (k : ℕ)
    (hL : Summable L) (hLk : L k=0) (heq : ∀j,j≠k → f j=Real.exp (L j)) :
    Multipliable f := by
  classical
  have ht := (Real.continuous_exp.tendsto (∑'j,L j)).comp hL.hasSum
  have hp : HasProd (fun j=>Real.exp (L j)) (Real.exp (∑'j,L j)) := by
    unfold HasProd
    convert! ht using 1
    funext S
    exact (Real.exp_sum S L).symm
  have hsingle : HasProd (fun j=>if j=k then f k else 1) (f k) := hasProd_ite_eq k (f k)
  have h := hp.mul hsingle
  have hcongr : (fun j=>Real.exp (L j)*(if j=k then f k else 1))=f := by
    funext j
    by_cases hj : j=k
    · subst j;simp only [hLk,Real.exp_zero,ite_true,one_mul]
    · simp only [if_neg hj,mul_one,←heq j hj]
  rw [hcongr] at h
  exact h.multipliable

#print axioms abs_log_sub_log_le_lower_bound
#print axioms abs_log_norm_sub_log_norm_le
#print axioms abs_log_normalization_le
#print axioms multipliable_of_exp_except_one

end Cantor.InverseSpectral.InfiniteAbel
