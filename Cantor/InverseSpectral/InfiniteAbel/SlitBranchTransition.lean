module

public import Cantor.InverseSpectral.InfiniteAbel.GreenLocalTransport
public import Cantor.Operators.RaySquareRoot
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-! # Actual upper/lower slit branches and the constructed Green transport

The logarithm is genuinely analytic on the complement of the positive
ray. Its actual ordinary upper and lower limits are compared by the
checked transport/local-log formula and continuity of the actual
exponential-integral transport. No boundary character identity is an input.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators
open scoped Topology

theorem circleMap_avoids_positive_ray {r t : ℝ} (hr : 0<r)
    (ht : t∈Ioo 0 (2*Real.pi)) : circleMap 0 r t∉realRay 0 := by
  intro hz
  change (circleMap 0 r t).im=0 ∧ 0≤(circleMap 0 r t).re at hz
  rcases lt_trichotomy t Real.pi with h|h|h
  · have him : 0<(circleMap 0 r t).im := by
      rw [circleMap_zero_im]
      exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi ht.1 h)
    rw [hz.1] at him
    exact lt_irrefl _ him
  · subst t
    have hre : (circleMap 0 r Real.pi).re= -r := by rw [circleMap_zero_re,Real.cos_pi];ring
    rw [hre] at hz
    linarith [hz.2]
  · have hs : 0<Real.sin (2*Real.pi-t) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith)
    rw [Real.sin_two_pi_sub] at hs
    have him : (circleMap 0 r t).im<0 := by
      rw [circleMap_zero_im]
      exact mul_neg_of_pos_of_neg hr (by linarith)
    rw [hz.1] at him
    exact lt_irrefl _ him

theorem circleMap_tendsto_upper_at_zero {r : ℝ} (hr : 0<r) :
    Tendsto (circleMap 0 r) (𝓝[>] 0)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] (r:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have heq : circleMap 0 r 0=(r:ℂ) := by
      apply Complex.ext <;> simp only [circleMap_zero_re,circleMap_zero_im,
        Real.cos_zero,Real.sin_zero,mul_one,mul_zero,ofReal_re,ofReal_im]
    rw [←heq]
    exact (continuous_circleMap 0 r).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    change 0<(circleMap 0 r t).im
    rw [circleMap_zero_im]
    exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)

theorem circleMap_tendsto_lower_at_two_pi {r : ℝ} (hr : 0<r) :
    Tendsto (circleMap 0 r) (𝓝[<] (2*Real.pi))
      (𝓝[{z : ℂ|z.im<0}] (r:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have heq : circleMap 0 r (2*Real.pi)=(r:ℂ) := by
      apply Complex.ext <;> simp only [circleMap_zero_re,circleMap_zero_im,
        Real.cos_two_pi,Real.sin_two_pi,mul_one,mul_zero,ofReal_re,ofReal_im]
    rw [←heq]
    exact (continuous_circleMap 0 r).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (show Real.pi<2*Real.pi by linarith [Real.pi_pos])] with t ht
    have hs : 0<Real.sin (2*Real.pi-t) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1])
    rw [Real.sin_two_pi_sub] at hs
    change (circleMap 0 r t).im<0
    rw [circleMap_zero_im]
    exact mul_neg_of_pos_of_neg hr (by linarith)

theorem slit_branches_eq_greenCircleTransport {u : ℂ → ℝ} {r : ℝ} (hr : 0<r)
    (hu : ∀z∈sphere (0:ℂ) r,HarmonicAt u z) {L : ℂ → ℂ}
    (hL : AnalyticOnNhd ℂ L (realRay 0)ᶜ)
    (hre : ∀z∈(realRay 0)ᶜ,(L z).re= -u z) {a b : ℂ}
    (hplus : Tendsto (fun z => Complex.exp (L z))
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] (r:ℂ)) (𝓝 a))
    (hminus : Tendsto (fun z => Complex.exp (L z))
      (𝓝[{z : ℂ|z.im<0}] (r:ℂ)) (𝓝 b)) :
    b=a*greenCircleTransport u r (2*Real.pi) := by
  have ho : IsOpen (realRay 0)ᶜ := by
    have hc : IsClosed (realRay 0) :=
      (isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_re)
    exact hc.isOpen_compl
  let C : ℂ := greenCircleTransport u r Real.pi*Complex.exp (-L (circleMap 0 r Real.pi))
  have hform (t : ℝ) (ht : t∈Ioo 0 (2*Real.pi)) :
      greenCircleTransport u r t=C*Complex.exp (L (circleMap 0 r t)) := by
    have hs (s : ℝ) (hs : s∈uIcc Real.pi t) : s∈Ioo 0 (2*Real.pi) := by
      rcases le_total Real.pi t with h|h
      · rw [uIcc_of_le h] at hs
        constructor <;> linarith [hs.1,hs.2,ht.1,ht.2,Real.pi_pos]
      · rw [uIcc_of_ge h] at hs
        constructor <;> linarith [hs.1,hs.2,ht.1,ht.2,Real.pi_pos]
    have hlog := greenCircleTransport_local_log hr.le hu
      (a:=Real.pi) (b:=t)
      (fun s hst => (hL _ (circleMap_avoids_positive_ray hr (hs s hst))).differentiableAt)
      (fun s hst => by
        filter_upwards [ho.mem_nhds (circleMap_avoids_positive_ray hr (hs s hst))] with z hz
        exact hre z hz)
    rw [hlog,sub_eq_add_neg,Complex.exp_add]
    dsimp only [C]
    ring
  have hTc : Continuous (greenCircleTransport u r) :=
    continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_greenCircleTransport hr.le hu t).continuousAt)
  have hzero : (1:ℂ)=C*a := by
    have ht : Tendsto (greenCircleTransport u r) (𝓝[>] 0) (𝓝 (1:ℂ)) := by
      simpa only [greenCircleTransport_zero] using!
        (hTc.tendsto 0).mono_left nhdsWithin_le_nhds
    have heq : greenCircleTransport u r=ᶠ[𝓝[>] 0]
        (fun t => C*Complex.exp (L (circleMap 0 r t))) := by
      filter_upwards [Ioo_mem_nhdsGT (show 0<2*Real.pi by positivity)] with t ht
      exact hform t ht
    exact tendsto_nhds_unique (ht.congr' heq)
      (tendsto_const_nhds.mul (hplus.comp (circleMap_tendsto_upper_at_zero hr)))
  have hfinal : greenCircleTransport u r (2*Real.pi)=C*b := by
    have ht := (hTc.tendsto (2*Real.pi)).mono_left
      (show 𝓝[<] (2*Real.pi)≤𝓝 (2*Real.pi) from nhdsWithin_le_nhds)
    have heq : greenCircleTransport u r=ᶠ[𝓝[<] (2*Real.pi)]
        (fun t => C*Complex.exp (L (circleMap 0 r t))) := by
      filter_upwards [Ioo_mem_nhdsLT (show 0<2*Real.pi by positivity)] with t ht
      exact hform t ht
    exact tendsto_nhds_unique (ht.congr' heq)
      (tendsto_const_nhds.mul (hminus.comp (circleMap_tendsto_lower_at_two_pi hr)))
  calc
    b=(C*a)*b := by rw [←hzero];simp
    _=a*(C*b) := by ring
    _=a*greenCircleTransport u r (2*Real.pi) := by rw [←hfinal]

#print axioms circleMap_avoids_positive_ray
#print axioms circleMap_tendsto_upper_at_zero
#print axioms circleMap_tendsto_lower_at_two_pi
#print axioms slit_branches_eq_greenCircleTransport

end Cantor.InverseSpectral.InfiniteAbel
