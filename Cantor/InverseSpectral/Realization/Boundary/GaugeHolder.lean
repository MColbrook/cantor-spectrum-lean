module

public import TauCeti.Analysis.Holder.MeanValue
public import Mathlib.Analysis.Normed.Affine.Convex

/-! # Holder control from a genuine Lipschitz boundary-distance gauge

This generalizes the point-distance proof in Tau Ceti's
`holderOnWith_ball_of_norm_le_rpow_of_norm_fderiv_le_rpow` to any
nonnegative 1-Lipschitz gauge. The proof uses the same near/far split and
the actual mean value inequality, with no supplied regularity conclusion.
The intended gauge is the actual distance to the original real carrier.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Realization.Boundary

open Set Metric NormedSpace
open scoped NNReal

theorem holderOnWith_of_lipschitz_gauge_power_bounds
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : E→ℝ} (hd : LipschitzWith 1 d) {S : Set E} (hS : Convex ℝ S)
    (hd0 : ∀x∈S,0≤d x) {f : E→F} {A B alpha : ℝ≥0} (halpha : alpha≤1)
    (hvalue : ∀x∈S,‖f x‖≤A*(d x)^(alpha:ℝ))
    (hder : ∀x∈S,0<d x → DifferentiableAt ℝ f x ∧
      ‖fderiv ℝ f x‖≤B*(d x)^((alpha:ℝ)-1)) :
    HolderOnWith (B+4*A) alpha f S := by
  have halpha' : (alpha:ℝ)≤1 := halpha
  have hgauge (x y : E) : |d x-d y|≤dist x y := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hd.dist_le_mul x y
  have H (x : E) (hx : x∈S) (y : E) (hy : y∈S) (hdy : d y≤d x) :
      ‖f x-f y‖≤((B+4*A:ℝ≥0):ℝ)*‖x-y‖^(alpha:ℝ) := by
    by_cases hxy : x=y
    · subst y
      simp only [sub_self,norm_zero]
      positivity
    have hr : 0<‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    by_cases hnear : 2*‖x-y‖<d x
    · have hsegment : ∀z∈segment ℝ x y,z∈S ∧ ‖x-y‖≤d z := by
        intro z hz
        have hdist : dist x z≤‖x-y‖ := by
          have h := dist_add_dist_of_mem_segment hz
          rw [dist_eq_norm x y] at h
          linarith [dist_nonneg (x:=z) (y:=y)]
        have hdiff := (abs_le.mp (hgauge x z)).2
        exact ⟨hS.segment_subset hx hy hz,by linarith⟩
      have hbound : ∀z∈segment ℝ x y,‖fderiv ℝ f z‖≤B*‖x-y‖^((alpha:ℝ)-1) := by
        intro z hz
        have hdz : 0<d z := hr.trans_le (hsegment z hz).2
        exact (hder z (hsegment z hz).1 hdz).2.trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr
            (hsegment z hz).2 (by linarith)) B.property)
      have hmv := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => (hder z (hsegment z hz).1 (hr.trans_le (hsegment z hz).2)).1)
        hbound (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
      have hpower : B*‖x-y‖^((alpha:ℝ)-1)*‖x-y‖=B*‖x-y‖^(alpha:ℝ) := by
        rw [Real.rpow_sub_one hr.ne',mul_assoc,div_mul_cancel₀ _ hr.ne']
      apply hmv.trans
      rw [hpower]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
      exact_mod_cast (show B≤B+4*A from le_add_of_nonneg_right (show 0≤4*A from zero_le))
    · have hdx : d x≤2*‖x-y‖ := le_of_not_gt hnear
      have htwo : (2:ℝ)^(alpha:ℝ)≤2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le one_le_two halpha'
      have hp (z : E) (hz : z∈S) (hdz : d z≤d x) : (d z)^(alpha:ℝ)≤2*‖x-y‖^(alpha:ℝ) := by
        calc
          _≤(2*‖x-y‖)^(alpha:ℝ) := Real.rpow_le_rpow (hd0 z hz) (hdz.trans hdx) alpha.property
          _=(2:ℝ)^(alpha:ℝ)*‖x-y‖^(alpha:ℝ) := Real.mul_rpow (by norm_num) (norm_nonneg _)
          _≤2*‖x-y‖^(alpha:ℝ) := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg (norm_nonneg _) _)
      have hfx := (hvalue x hx).trans (mul_le_mul_of_nonneg_left (hp x hx le_rfl) A.property)
      have hfy := (hvalue y hy).trans (mul_le_mul_of_nonneg_left (hp y hy hdy) A.property)
      push_cast
      calc
        ‖f x-f y‖≤‖f x‖+‖f y‖ := norm_sub_le _ _
        _≤A*(2*‖x-y‖^(alpha:ℝ))+A*(2*‖x-y‖^(alpha:ℝ)) := add_le_add hfx hfy
        _=4*A*‖x-y‖^(alpha:ℝ) := by ring
        _≤(B+4*A)*‖x-y‖^(alpha:ℝ) := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left B.property) (Real.rpow_nonneg (norm_nonneg _) _)
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  simp only [dist_eq_norm]
  rcases le_total (d y) (d x) with h | h
  · exact H x hx y hy h
  · rw [norm_sub_rev (f x),norm_sub_rev x]
    exact H y hy x hx h

#print axioms holderOnWith_of_lipschitz_gauge_power_bounds

end Cantor.InverseSpectral.Realization.Boundary
