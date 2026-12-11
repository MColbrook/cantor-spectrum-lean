module

public import Cantor.InverseSpectral.InfiniteAbel.AdditiveSlitBranchLimits
public import Cantor.InverseSpectral.DirectCauchy.CauchyBoundary.NontangentialImaginary
public import Cantor.InverseSpectral.HomogeneousPW.HarmonicComposition

/-! # Full slit limits from a genuine local nonzero analytic exponential

Actual local harmonic conjugation and base-value rigidity match the
logarithms themselves. This reuses the attributed checked additive
slit-log matching theorem; no boundary limit or logarithm-lift oracle
is assumed. The half-jump identity retains the exact sign.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open UpperHalfPlane (upperHalfPlaneSet)
open Cantor.Operators Cantor.InverseSpectral.DirectCauchy
open Cantor.InverseSpectral.HomogeneousPW
open scoped Topology ComplexConjugate

theorem exists_full_upper_log_limit_of_analytic_nonzero_exponential
    {L Q : ℂ→ℂ} {r : ℝ} (hQ : AnalyticAt ℂ Q (r:ℂ)) (hQ0 : Q (r:ℂ)≠0)
    (hL : AnalyticOnNhd ℂ L (realRay 0)ᶜ)
    (hExp : ∀z : ℂ,z.im≠0 → Complex.exp (L z)=Q z) :
    ∃a : ℂ,Tendsto L (𝓝[upperHalfPlaneSet] (r:ℂ)) (𝓝 a) ∧ Complex.exp a=Q (r:ℂ) := by
  have hLog : HarmonicAt (fun z : ℂ => Real.log ‖z‖) (Q (r:ℂ)) := by
    simpa only [sub_zero] using!
      harmonicAt_log_norm_sub_of_finrank_eq_two (E:=ℂ) (by simp) hQ0
  have hu : HarmonicAt (fun z : ℂ => -Real.log ‖Q z‖) (r:ℂ) := by
    simpa only [Function.comp_def,Pi.neg_apply] using! (harmonicAt_comp_analyticAt hLog hQ).neg
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp
    (isOpen_setOfPred_harmonicAt (f:=fun z : ℂ => -Real.log ‖Q z‖)) (r:ℂ) hu
  obtain ⟨z0,hz0,hz0H⟩ := exists_upper_point_real_disc r hR
  have hcut {z : ℂ} (hz : z∈upperHalfPlaneSet) : z∉realRay 0 := fun h => hz.ne' h.1
  have hre (z : ℂ) (hz : z∈ball (r:ℂ) R∩upperHalfPlaneSet) :
      (L z).re= -(-Real.log ‖Q z‖) := by
    have hn := congrArg norm (hExp z hz.2.ne')
    rw [Complex.norm_exp] at hn
    rw [neg_neg,←hn,Real.log_exp]
  obtain ⟨A,hA,hmatch⟩ := exists_matching_ball_log_on_overlap hball
    (isOpen_ball.inter UpperHalfPlane.isOpen_upperHalfPlaneSet)
    (((convex_ball (r:ℂ) R).inter (convex_halfSpace_im_gt 0)).isPreconnected) inter_subset_left
    (hL.mono (fun z hz => hcut hz.2)) hre ⟨hz0,hz0H⟩
  have hcenter : (r:ℂ)∈ball (r:ℂ) R := by simpa only [mem_ball,dist_self] using hR
  have ht : Tendsto L (𝓝[upperHalfPlaneSet] (r:ℂ)) (𝓝 (A (r:ℂ))) := by
    apply ((hA _ hcenter).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (r:ℂ) hR)] with z hz hn
    exact hmatch ⟨hn,hz⟩
  have hpath : Tendsto (fun y : ℝ => (r:ℂ)+(y:ℂ)*I) (𝓝[>] (0:ℝ))
      (𝓝[upperHalfPlaneSet] (r:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
        (((Complex.continuous_ofReal.tendsto 0).mul_const I).const_add (r:ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      change 0<(((r:ℂ)+(y:ℂ)*I)).im
      simpa using hy
  letI : (𝓝[upperHalfPlaneSet] (r:ℂ)).NeBot := hpath.neBot
  have hlim := Complex.continuous_exp.continuousAt.tendsto.comp ht
  have heq : (fun z => Complex.exp (L z))=ᶠ[𝓝[upperHalfPlaneSet] (r:ℂ)] Q := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hExp z hz.ne'
  exact ⟨A (r:ℂ),ht,tendsto_nhds_unique (hlim.congr' heq) (hQ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)⟩

theorem full_lower_log_limit_of_conjugation {L : ℂ→ℂ} {r : ℝ} {a : ℂ}
    (hupper : Tendsto L (𝓝[upperHalfPlaneSet] (r:ℂ)) (𝓝 a))
    (hconj : ∀z : ℂ,z∉realRay 0 → L (conj z)=conj (L z)) :
    Tendsto L (𝓝[{z : ℂ | z.im<0}] (r:ℂ)) (𝓝 (conj a)) := by
  have hmap : Tendsto (conj : ℂ→ℂ) (𝓝[{z : ℂ | z.im<0}] (r:ℂ))
      (𝓝[upperHalfPlaneSet] (r:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa only [Complex.conj_ofReal] using!
        (Complex.continuous_conj.tendsto (r:ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change 0<(conj z).im
      simpa only [conj_im] using neg_pos.mpr hz
  have ht := Complex.continuous_conj.continuousAt.tendsto.comp (hupper.comp hmap)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hfree : conj z∉realRay 0 := by
    intro h
    have hp : 0<(conj z).im := by simpa only [conj_im] using neg_pos.mpr hz
    exact hp.ne' h.1
  simpa only [Function.comp_def,conj_conj] using (hconj (conj z) hfree).symm

theorem exp_half_conjugate_sub_eq_conj_div_norm (a : ℂ) :
    Complex.exp ((conj a-a)/2)=conj (Complex.exp a)/(‖Complex.exp a‖:ℂ) := by
  have harg : (conj a-a)/2=conj a-(a.re:ℂ) := by
    apply Complex.ext <;> simp [Complex.div_re,Complex.div_im] <;> ring
  rw [harg,Complex.exp_sub,Complex.exp_conj,←Complex.ofReal_exp,←Complex.norm_exp]

#print axioms exists_full_upper_log_limit_of_analytic_nonzero_exponential
#print axioms full_lower_log_limit_of_conjugation
#print axioms exp_half_conjugate_sub_eq_conj_div_norm

end Cantor.InverseSpectral.InfiniteAbel
