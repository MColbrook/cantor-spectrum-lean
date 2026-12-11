module

public import Cantor.InverseSpectral.InfiniteAbel.UpperSlitRoot
public import Cantor.Operators.RayGreenAtInfinity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Genuine logarithmic node-ratio bounds on the spectral slit plane

For nonnegative nodes x,c the branch log(x-z)-log(c-z) is analytic
through the negative physical axis. The actual complex mean-value
estimate bounds it by |x-c| divided by the distance to the spectral ray.
No branch-continuation or convergence estimate is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Set Metric
open Cantor.Operators
open scoped Topology

theorem node_sub_mem_slitPlane {z : ℂ} (hz : z ∉ realRay 0) {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ)-z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  by_cases him : z.im = 0
  · left
    have hre : z.re < 0 := by
      by_contra h
      exact hz ⟨him, le_of_not_gt h⟩
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith
  · right
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_ne_zero] using him

theorem norm_log_node_sub_le {z : ℂ} (hz : z ∉ realRay 0) {x c delta : ℝ}
    (hx : 0 ≤ x) (hc : 0 ≤ c) (hd : 0 < delta)
    (hbound : ∀ t : ℝ, 0 ≤ t → delta ≤ ‖(t : ℂ)-z‖) :
    ‖Complex.log ((x : ℂ)-z)-Complex.log ((c : ℂ)-z)‖ ≤ delta⁻¹*|x-c| := by
  let S : Set ℂ := (fun t : ℝ => (t : ℂ)-z) '' Ici 0
  have hS : Convex ℝ S := by
    rintro u ⟨t, ht, rfl⟩ v ⟨q, hq, rfl⟩ a b ha hb hab
    refine ⟨a*t+b*q, add_nonneg (mul_nonneg ha ht) (mul_nonneg hb hq), ?_⟩
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.real_smul]
    have habC : (a : ℂ)+(b : ℂ)=1 := by exact_mod_cast hab
    linear_combination z*habC
  have hslit : ∀ w ∈ S, w ∈ Complex.slitPlane := by
    rintro w ⟨t, ht, rfl⟩
    exact node_sub_mem_slitPlane hz ht
  have hderiv : ∀ w ∈ S, HasDerivWithinAt Complex.log w⁻¹ S w :=
    fun w hw => (Complex.hasDerivAt_log (hslit w hw)).hasDerivWithinAt
  have hnorm : ∀ w ∈ S, ‖w⁻¹‖ ≤ delta⁻¹ := by
    rintro w ⟨t, ht, rfl⟩
    rw [norm_inv]
    exact inv_anti₀ hd (hbound t ht)
  have h := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hnorm
    (mem_image_of_mem _ hc) (mem_image_of_mem _ hx)
  have heq : ((x : ℂ)-z)-((c : ℂ)-z) = ((x-c : ℝ) : ℂ) := by push_cast; ring
  simpa only [heq, Complex.norm_real, Real.norm_eq_abs] using h

theorem norm_log_node_negative_one_le {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) :
    ‖Complex.log ((x : ℂ)+1)-Complex.log ((c : ℂ)+1)‖ ≤ |x-c| := by
  have hz : (-1 : ℂ) ∉ realRay 0 := by
    intro h
    have hr := h.2
    norm_num at hr
  have h := norm_log_node_sub_le hz hx hc (show (0 : ℝ)<1 by norm_num) (fun t ht => ?_)
  · simpa only [inv_one, one_mul, sub_neg_eq_add] using h
  · have heq : (t : ℂ)-(-1) = ((t+1 : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith

theorem exists_compact_node_log_bound {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ (realRay 0)ᶜ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x c : ℝ, 0 ≤ x → 0 ≤ c → ∀ z ∈ K,
      ‖Complex.log ((x : ℂ)-z)-Complex.log ((c : ℂ)-z)‖ ≤ C*|x-c| := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, by simp⟩
  have hdist : Continuous (fun z : ℂ => infDist z (realRay 0)) := continuous_infDist_pt _
  obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn hne hdist.continuousOn
  let delta := infDist z0 (realRay 0)
  have hd : 0 < delta := (isClosed_realRay 0).notMem_iff_infDist_pos ⟨0, by simp [realRay]⟩ |>.mp (hsub hz0)
  refine ⟨delta⁻¹, inv_nonneg.mpr hd.le, fun x c hx hc z hz => ?_⟩
  apply norm_log_node_sub_le (hsub hz) hx hc hd
  intro t ht
  have htRay : (t : ℂ) ∈ realRay 0 := ⟨by simp, by exact_mod_cast ht⟩
  have hb := (hmin hz).trans (infDist_le_dist_of_mem htRay)
  simpa only [dist_eq_norm, norm_sub_rev] using hb

#print axioms node_sub_mem_slitPlane
#print axioms norm_log_node_sub_le
#print axioms norm_log_node_negative_one_le
#print axioms exists_compact_node_log_bound

end Cantor.InverseSpectral.InfiniteAbel
