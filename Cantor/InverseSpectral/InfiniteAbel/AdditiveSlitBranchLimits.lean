module

public import Cantor.InverseSpectral.InfiniteAbel.SlitBranchLimits

/-! # Full additive logarithm limits without losing integer periods

This generalizes the checked upper-half-disc matching proof in
`GreenLogDiscExtension`: real-part rigidity matches the logarithms
themselves, using an actual base value on each connected overlap.
Consequently their full limits retain the additive phase, before any
exponential or half-exponential is taken.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open UpperHalfPlane (upperHalfPlaneSet)
open Cantor.Operators
open scoped Topology ENNReal ComplexConjugate

theorem exists_matching_ball_log_on_overlap {u : ℂ→ℝ} {a : ℂ} {R : ℝ} {L : ℂ→ℂ}
    (hu : HarmonicOnNhd u (ball a R)) {S : Set ℂ} (hSo : IsOpen S)
    (hSc : IsPreconnected S) (hsub : S⊆ball a R) (hL : AnalyticOnNhd ℂ L S)
    (hre : ∀z∈S,(L z).re= -u z) {z0 : ℂ} (hz0 : z0∈S) :
    ∃A : ℂ→ℂ,AnalyticOnNhd ℂ A (ball a R) ∧ EqOn A L S := by
  obtain ⟨B,hB,hBr⟩ := hu.neg.exists_analyticOnNhd_ball_re_eq
  let A : ℂ→ℂ := fun z=>B z-B z0+L z0
  have hA : AnalyticOnNhd ℂ A (ball a R) := (hB.sub analyticOnNhd_const).add analyticOnNhd_const
  have hAr (z : ℂ) (hz : z∈S) : (A z).re= -u z := by
    have h1 : (B z).re= -u z := hBr (hsub hz)
    have h0 : (B z0).re= -u z0 := hBr (hsub hz0)
    change (B z-B z0+L z0).re= -u z
    simp only [add_re,sub_re,h1,h0,hre z0 hz0]
    ring
  refine ⟨A,hA,analytic_eqOn_of_re_eq_and_base_eq hSo hSc
    (hA.differentiableOn.mono hsub) hL.differentiableOn ?_ hz0 ?_⟩
  · intro z hz
    rw [hAr z hz,hre z hz]
  · simp only [A,sub_self,zero_add]

theorem exists_additive_slit_branch_limits {u : ℂ→ℝ} {r : ℝ} {L : ℂ→ℂ}
    (hu : HarmonicAt u (r : ℂ))
    (hL : AnalyticOnNhd ℂ L (realRay 0)ᶜ)
    (hre : ∀z∈(realRay 0)ᶜ,(L z).re= -u z) :
    ∃a b : ℂ,Tendsto L (𝓝[upperHalfPlaneSet] (r : ℂ)) (𝓝 a) ∧
      Tendsto L (𝓝[{z : ℂ|z.im<0}] (r : ℂ)) (𝓝 b) := by
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt (f := u)) (r : ℂ) hu
  have hG : HarmonicOnNhd u (ball (r : ℂ) R) := hball
  have hCutU {z : ℂ} (hz : z∈upperHalfPlaneSet) : z∉realRay 0 := fun h=>(ne_of_gt hz) h.1
  have hCutD {z : ℂ} (hz : z.im<0) : z∉realRay 0 := fun h=>(ne_of_lt hz) h.1
  obtain ⟨z0,hz0,hz0U⟩ := exists_upper_point_real_disc r hR
  have hz0D : conj z0∈ball (r : ℂ) R∩{z : ℂ|z.im<0} := by
    constructor
    · have heq : dist (conj z0) (r : ℂ)=dist z0 (r : ℂ) := by
        simpa only [Complex.conj_ofReal] using Complex.dist_conj_conj z0 (r : ℂ)
      simpa only [mem_ball,heq] using hz0
    · change (conj z0).im<0
      simpa only [conj_im] using neg_neg_of_pos hz0U
  obtain ⟨A,hA,hmatchA⟩ := exists_matching_ball_log_on_overlap hG
    (isOpen_ball.inter UpperHalfPlane.isOpen_upperHalfPlaneSet)
    (((convex_ball (r : ℂ) R).inter (convex_halfSpace_im_gt 0)).isPreconnected) inter_subset_left
    (hL.mono (by intro z hz;exact hCutU hz.2)) (fun z hz=>hre z (hCutU hz.2)) ⟨hz0,hz0U⟩
  obtain ⟨B,hB,hmatchB⟩ := exists_matching_ball_log_on_overlap hG
    (isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const))
    (((convex_ball (r : ℂ) R).inter (convex_halfSpace_im_lt 0)).isPreconnected) inter_subset_left
    (hL.mono (by intro z hz;exact hCutD hz.2)) (fun z hz=>hre z (hCutD hz.2)) hz0D
  have hcenter : (r : ℂ)∈ball (r : ℂ) R := by simpa only [mem_ball,dist_self] using hR
  have hnear : ball (r : ℂ) R∈𝓝 (r : ℂ) := Metric.ball_mem_nhds _ hR
  refine ⟨A (r : ℂ),B (r : ℂ),?_,?_⟩
  · apply ((hA _ hcenter).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hnear] with z hz hn
    exact hmatchA ⟨hn,hz⟩
  · apply ((hB _ hcenter).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hnear] with z hz hn
    exact hmatchB ⟨hn,hz⟩

#print axioms exists_matching_ball_log_on_overlap
#print axioms exists_additive_slit_branch_limits

end Cantor.InverseSpectral.InfiniteAbel
