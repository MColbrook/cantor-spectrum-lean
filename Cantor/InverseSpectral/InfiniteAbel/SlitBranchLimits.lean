module

public import Cantor.InverseSpectral.InfiniteAbel.GapGreenLogContinuation
public import Cantor.InverseSpectral.InfiniteAbel.SlitBranchTransition

/-! # Constructed full nonzero limits of actual slit branches

A harmonic real part has a genuine analytic conjugate on a disc about
the real observation point. On each connected half-disc the original
exponential and the conjugate exponential have equal modulus, hence
differ by a unit constant. This constructs both full one-sided limits;
no symmetry, non-tangential-to-full upgrade, or boundary value is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open UpperHalfPlane (upperHalfPlaneSet)
open Cantor.Operators
open scoped Topology ENNReal ComplexConjugate

theorem exists_nonzero_slit_branch_limits {u : ℂ→ℝ} {r : ℝ} {L : ℂ→ℂ}
    (hu : HarmonicAt u (r : ℂ))
    (hL : AnalyticOnNhd ℂ L (realRay 0)ᶜ)
    (hre : ∀z∈(realRay 0)ᶜ,(L z).re= -u z) :
    ∃a b : ℂ,a≠0 ∧ b≠0 ∧
      Tendsto (fun z=>Complex.exp (L z)) (𝓝[upperHalfPlaneSet] (r : ℂ)) (𝓝 a) ∧
      Tendsto (fun z=>Complex.exp (L z)) (𝓝[{z : ℂ|z.im<0}] (r : ℂ)) (𝓝 b) := by
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt (f := u)) (r : ℂ) hu
  have hG : HarmonicOnNhd u (ball (r : ℂ) R) := hball
  obtain ⟨B,hB,hBr⟩ := hG.neg.exists_analyticOnNhd_ball_re_eq
  have hrealB (z : ℂ) (hz : z∈ball (r : ℂ) R) : (B z).re= -u z := hBr hz
  have hB0 : ∀z,Complex.exp (B z)≠0 := fun z=>Complex.exp_ne_zero _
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
  have hnormU : ∀z∈ball (r : ℂ) R∩upperHalfPlaneSet,‖Complex.exp (L z)‖=‖Complex.exp (B z)‖ := by
    intro z hz
    rw [Complex.norm_exp,Complex.norm_exp,hre z (hCutU hz.2),hrealB z hz.1]
  have hnormD : ∀z∈ball (r : ℂ) R∩{z : ℂ|z.im<0},‖Complex.exp (L z)‖=‖Complex.exp (B z)‖ := by
    intro z hz
    rw [Complex.norm_exp,Complex.norm_exp,hre z (hCutD hz.2),hrealB z hz.1]
  have hUo : IsOpen (ball (r : ℂ) R∩upperHalfPlaneSet) :=
    isOpen_ball.inter UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hDo : IsOpen (ball (r : ℂ) R∩{z : ℂ|z.im<0}) :=
    isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const)
  obtain ⟨cU,hcU,hmatchU⟩ := eq_unit_mul_of_analytic_equal_norm hUo
    (((convex_ball (r : ℂ) R).inter (convex_halfSpace_im_gt 0)).isPreconnected) ⟨z0,hz0,hz0U⟩
    (((hL.differentiableOn.mono (by intro z hz;exact hCutU hz.2)).cexp))
    ((hB.differentiableOn.mono inter_subset_left).cexp) (fun z _=>hB0 z) hnormU
  obtain ⟨cD,hcD,hmatchD⟩ := eq_unit_mul_of_analytic_equal_norm hDo
    (((convex_ball (r : ℂ) R).inter (convex_halfSpace_im_lt 0)).isPreconnected) ⟨conj z0,hz0D⟩
    (((hL.differentiableOn.mono (by intro z hz;exact hCutD hz.2)).cexp))
    ((hB.differentiableOn.mono inter_subset_left).cexp) (fun z _=>hB0 z) hnormD
  have hcU0 : cU≠0 := by intro heq;rw [heq,norm_zero] at hcU;norm_num at hcU
  have hcD0 : cD≠0 := by intro heq;rw [heq,norm_zero] at hcD;norm_num at hcD
  have hcenter : (r : ℂ)∈ball (r : ℂ) R := by simpa only [mem_ball,dist_self] using hR
  have hBc : ContinuousAt (fun z=>Complex.exp (B z)) (r : ℂ) := (hB _ hcenter).continuousAt.cexp
  have hnear : ball (r : ℂ) R∈𝓝 (r : ℂ) := Metric.ball_mem_nhds _ hR
  refine ⟨cU*Complex.exp (B (r : ℂ)),cD*Complex.exp (B (r : ℂ)),
    mul_ne_zero hcU0 (hB0 _),mul_ne_zero hcD0 (hB0 _),?_,?_⟩
  · apply (tendsto_const_nhds.mul (hBc.tendsto.mono_left nhdsWithin_le_nhds)).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hnear] with z hz hn
    exact (hmatchU z ⟨hn,hz⟩).symm
  · apply (tendsto_const_nhds.mul (hBc.tendsto.mono_left nhdsWithin_le_nhds)).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hnear] with z hz hn
    exact (hmatchD z ⟨hn,hz⟩).symm

theorem exists_nonzero_slit_limits_and_transport {u : ℂ→ℝ} {r : ℝ} {L : ℂ→ℂ}
    (hr : 0<r) (hu : ∀z∈sphere (0 : ℂ) r,HarmonicAt u z)
    (hL : AnalyticOnNhd ℂ L (realRay 0)ᶜ)
    (hre : ∀z∈(realRay 0)ᶜ,(L z).re= -u z) :
    ∃a b : ℂ,a≠0 ∧ b≠0 ∧
      Tendsto (fun z=>Complex.exp (L z)) (𝓝[upperHalfPlaneSet] (r : ℂ)) (𝓝 a) ∧
      Tendsto (fun z=>Complex.exp (L z)) (𝓝[{z : ℂ|z.im<0}] (r : ℂ)) (𝓝 b) ∧
      b=a*greenCircleTransport u r (2*Real.pi) := by
  have hrS : (r : ℂ)∈sphere (0 : ℂ) r := by
    simp only [mem_sphere,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  obtain ⟨a,b,ha,hb,hplus,hminus⟩ := exists_nonzero_slit_branch_limits (hu _ hrS) hL hre
  exact ⟨a,b,ha,hb,hplus,hminus,slit_branches_eq_greenCircleTransport hr hu hL hre hplus hminus⟩

#print axioms exists_nonzero_slit_branch_limits
#print axioms exists_nonzero_slit_limits_and_transport

end Cantor.InverseSpectral.InfiniteAbel
