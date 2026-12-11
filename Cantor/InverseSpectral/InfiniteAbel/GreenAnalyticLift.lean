module

public import Cantor.InverseSpectral.InfiniteAbel.GreenLocalTransport

/-! # The constructed Green transport is an actual analytic continuation

At every point of the circle, genuine local harmonic conjugation gives
a holomorphic logarithm. The checked local scalar ODE identity identifies
its normalized exponential with the actual transport on a time
neighborhood. Thus the endpoint multiplier belongs to an actual chain
of local holomorphic branches, rather than a formal period definition.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open scoped Topology

theorem exists_local_analytic_greenCircleTransport {u : ℂ → ℝ} {r : ℝ} (hr : 0≤r)
    (hu : ∀ z∈sphere (0 : ℂ) r,HarmonicAt u z) (t₀ : ℝ) :
    ∃ R : ℝ, 0<R ∧ ∃ B : ℂ → ℂ,
      AnalyticOnNhd ℂ B (ball (circleMap 0 r t₀) R) ∧
      B (circleMap 0 r t₀)=greenCircleTransport u r t₀ ∧
      (∀ z∈ball (circleMap 0 r t₀) R,B z≠0) ∧
      ∀ᶠ t in 𝓝 t₀,greenCircleTransport u r t=B (circleMap 0 r t) := by
  let z₀ : ℂ := circleMap 0 r t₀
  have hzu : HarmonicAt u z₀ := hu _ (circleMap_mem_sphere 0 hr t₀)
  obtain ⟨R,hR,hRu⟩ := Metric.eventually_nhds_iff_ball.mp hzu.eventually
  have hH : HarmonicOnNhd (fun z=> -u z) (ball z₀ R) := fun z hz => (hRu z hz).neg
  obtain ⟨L,hL,hRe⟩ := hH.exists_analyticOnNhd_ball_re_eq
  let B : ℂ → ℂ := fun z=>greenCircleTransport u r t₀*Complex.exp (L z-L z₀)
  have hBa : AnalyticOnNhd ℂ B (ball z₀ R) := by
    convert! analyticOnNhd_const.mul (hL.sub analyticOnNhd_const).cexp using 1
  have hB0 : B z₀=greenCircleTransport u r t₀ := by simp only [B,sub_self,Complex.exp_zero,mul_one]
  have hBn : ∀ z,B z≠0 := fun z=>mul_ne_zero (greenCircleTransport_ne_zero u r t₀) (Complex.exp_ne_zero _)
  have hpath : ∀ᶠ t in 𝓝 t₀,circleMap 0 r t∈ball z₀ R :=
    (continuous_circleMap 0 r).continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self hR))
  obtain ⟨delta,hdelta,hpathdelta⟩ := Metric.eventually_nhds_iff_ball.mp hpath
  refine ⟨R,hR,B,hBa,hB0,fun z _=>hBn z,?_⟩
  filter_upwards [Metric.ball_mem_nhds t₀ hdelta] with t ht
  have hbetween : ∀ s∈uIcc t₀ t,s∈ball t₀ delta := by
    intro s hs
    have htt : -delta<t-t₀ ∧ t-t₀<delta := abs_lt.mp (by simpa only [mem_ball,Real.dist_eq] using ht)
    rw [mem_ball,Real.dist_eq,abs_lt]
    rcases mem_uIcc.mp hs with hs | hs <;> constructor <;> linarith [hs.1,hs.2]
  have hLpath : ∀ s∈uIcc t₀ t,DifferentiableAt ℂ L (circleMap 0 r s) :=
    fun s hs=>(hL _ (hpathdelta s (hbetween s hs))).differentiableAt
  have hRepath : ∀ s∈uIcc t₀ t,(fun w=>(L w).re)=ᶠ[𝓝 (circleMap 0 r s)] (fun w=> -u w) := by
    intro s hs
    filter_upwards [isOpen_ball.mem_nhds (hpathdelta s (hbetween s hs))] with z hz
    exact hRe hz
  exact greenCircleTransport_local_log hr hu hLpath hRepath

#print axioms exists_local_analytic_greenCircleTransport

end Cantor.InverseSpectral.InfiniteAbel
