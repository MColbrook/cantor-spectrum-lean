module

public import Cantor.InverseSpectral.DirectCauchy.GapDivisorIteration.CompactLimit
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # The literal infinite divisor product is an actual probability transform

Summable node-reference displacements prove unconditional convergence
of the genuine product at every nonreal parameter. Actual supported
probability compactness then identifies that product times the original
Cauchy transform with an actual supported probability Cauchy transform.
No positivity or Herglotz representation of the product is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Set TauCeti
open scoped Topology BigOperators

theorem multipliable_gap_divisor_factors {c x : ℕ→ℝ}
    (hs : Summable (fun j => |c j-x j|)) {z : ℂ} (hz : z.im≠0) :
    Multipliable (fun j => (z-(x j:ℂ))/(z-(c j:ℂ))) := by
  let f : ℕ→ℂ := fun j => (((c j-x j:ℝ):ℂ)/(z-(c j:ℂ)))
  have hnorm (j : ℕ) : ‖f j‖ ≤ |c j-x j| * |z.im|⁻¹ := by
    have hden : |z.im|≤‖z-(c j:ℂ)‖ := by
      simpa only [sub_im,ofReal_im,sub_zero] using Complex.abs_im_le_norm (z-(c j:ℂ))
    change ‖((c j-x j:ℝ):ℂ)/(z-(c j:ℂ))‖≤_
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs]
    simpa only [div_eq_mul_inv] using
      div_le_div_of_nonneg_left (abs_nonneg (c j-x j)) (abs_pos.mpr hz) hden
  have hsum : Summable (fun j => ‖f j‖) :=
    (hs.mul_right |z.im|⁻¹).of_nonneg_of_le (fun j => norm_nonneg _) hnorm
  have hm := multipliable_one_add_of_summable hsum
  apply hm.congr
  intro j
  have hne : z-(c j:ℂ)≠0 := by
    intro heq
    have him := congrArg Complex.im heq
    exact hz (by simpa only [sub_im,ofReal_im,sub_zero,zero_im] using him)
  dsimp only [f]
  field_simp [hne]
  push_cast
  ring

theorem exists_probability_cauchy_transform_infinite_divisor_product
    {mu : Measure ℝ} [IsProbabilityMeasure mu] {K : Set ℝ}
    (hK : IsCompact K) (hsupport : mu Kᶜ=0) {a b c x : ℕ→ℝ}
    (hnull : ∀j,mu (Ioo (a j) (b j))=0)
    (hc : ∀j,c j∈Ioo (a j) (b j)) (hx : ∀j,x j∈Icc (a j) (b j))
    (hcinj : Function.Injective c) (hzero : ∀j,resolventTransform mu (c j:ℂ)=0)
    (hs : Summable (fun j => |c j-x j|)) :
    ∃nu : ProbabilityMeasure ℝ,(nu:Measure ℝ) Kᶜ=0 ∧
      ∀z : ℂ,z.im≠0 → resolventTransform (nu:Measure ℝ) z=
        (∏'j,(z-(x j:ℂ))/(z-(c j:ℂ)))*resolventTransform mu z := by
  obtain ⟨nu,hnu,s,hmono,hlim⟩ :=
    exists_actual_finite_divisor_probability_limit hK hsupport hnull hc hx hcinj hzero
  refine ⟨nu,hnu,?_⟩
  intro z hz
  have hprod := ((multipliable_gap_divisor_factors hs hz).hasProd.tendsto_prod_nat.mul_const
    (resolventTransform mu z)).comp hmono.tendsto_atTop
  have hzsup : z∉algebraMap ℝ ℂ '' mu.support := by
    rintro ⟨t,ht,heq⟩
    change (t:ℂ)=z at heq
    have him := congrArg Complex.im heq
    exact hz (by simpa only [ofReal_im] using him.symm)
  have hzc (j : ℕ) : z≠(c j:ℂ) := by
    intro heq
    exact hz (by simpa only [ofReal_im] using congrArg Complex.im heq)
  have hct := (hlim z hz).congr' (Eventually.of_forall (fun n =>
    resolventTransform_finiteGapDivisorMeasure hnull hc hx hcinj hzero (s n) hzsup
      (fun j _ => hzc j)))
  exact tendsto_nhds_unique hct hprod

#print axioms multipliable_gap_divisor_factors
#print axioms exists_probability_cauchy_transform_infinite_divisor_product

end Cantor.InverseSpectral.DirectCauchy
