module

public import Cantor.Operators.PerronGreenLimits
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import all Mathlib.Basic.Complex.Basic

/-! # Actual smooth zero-boundary removal of a Green pole

A genuine smooth bump equal to one near the pole cancels its logarithmic
singularity. The resulting actual function is smooth through the pole,
continuous and zero on a regular boundary, and harmonic outside the bump's
actual compact support. No forcing or Sobolev regularity is supplied.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Topology ContDiff Gradient Laplacian

def regularizedGreen (Ω : Set ℂ) (p : ℂ) (chi : ℂ→ℝ) (z : ℂ) : ℝ :=
  perronSolution Ω (poleLog p) z-(1-chi z)*poleLog p z

theorem regularizedGreen_eq_green_add (Ω : Set ℂ) (p : ℂ) (chi : ℂ→ℝ) (z : ℂ) :
    regularizedGreen Ω p chi z=perronGreen Ω p z+chi z*poleLog p z := by
  unfold regularizedGreen perronGreen
  ring

theorem regularizedGreen_eventuallyEq_correction (Ω : Set ℂ) (p : ℂ) (B : ContDiffBump p) :
    regularizedGreen Ω p B=ᶠ[𝓝 p] perronSolution Ω (poleLog p) := by
  filter_upwards [B.eventuallyEq_one] with z hz
  change perronSolution Ω (poleLog p) z-(1-B z)*poleLog p z=_
  rw [hz,Pi.one_apply,sub_self,zero_mul,sub_zero]

theorem contDiffOn_regularizedGreen {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {p : ℂ} (hp : p∈Ω) (B : ContDiffBump p) :
    ContDiffOn ℝ ∞ (regularizedGreen Ω p B) Ω := by
  intro z hz
  have hP : ContDiffAt ℝ ∞ (perronSolution Ω (poleLog p)) z :=
    (harmonicOnNhd_perronPoleLog hΩ hb hp z hz).analyticAt.contDiffAt
  by_cases hzp : z=p
  · subst z
    exact (hP.congr_of_eventuallyEq (regularizedGreen_eventuallyEq_correction Ω p B)).contDiffWithinAt
  · have hlog : ContDiffAt ℝ ∞ (poleLog p) z :=
      (harmonicAt_log_norm_sub_of_finrank_eq_two (by simp) hzp).analyticAt.contDiffAt
    exact (hP.sub ((contDiffAt_const.sub B.contDiffAt).mul hlog)).contDiffWithinAt

theorem continuousOn_regularizedGreen {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hreg : ∀ξ∈frontier Ω,∃w : ℂ→ℝ,IsBarrier Ω ξ w) {p : ℂ} (hp : p∈Ω)
    (B : ContDiffBump p) : ContinuousOn (regularizedGreen Ω p B) (closure Ω) := by
  have hP : ContinuousOn (perronSolution Ω (poleLog p)) (closure Ω) :=
    continuousOn_perronSolution hΩ hb hreg (continuousOn_poleLog_frontier hΩ hp)
  intro z hz
  by_cases hzp : z=p
  · subst z
    exact ((harmonicOnNhd_perronPoleLog hΩ hb hp p hp).1.continuousAt.congr
      (regularizedGreen_eventuallyEq_correction Ω p B).symm).continuousWithinAt
  · exact (hP z hz).sub
      ((continuousWithinAt_const.sub B.continuous.continuousAt.continuousWithinAt).mul
        (continuousAt_poleLog hzp).continuousWithinAt)

theorem regularizedGreen_eq_zero_frontier {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hreg : ∀ξ∈frontier Ω,∃w : ℂ→ℝ,IsBarrier Ω ξ w) {p : ℂ} (hp : p∈Ω)
    (B : ContDiffBump p) (hB : tsupport (B : ℂ→ℝ)⊆Ω) :
    ∀ξ∈frontier Ω,regularizedGreen Ω p B ξ=0 := by
  intro ξ hξ
  have hξout : ξ∉Ω := (hΩ.frontier_eq.subset hξ).2
  have hBzero : B ξ=0 := image_eq_zero_of_notMem_tsupport (fun h=>hξout (hB h))
  obtain ⟨w,hw⟩ := hreg ξ hξ
  rw [regularizedGreen_eq_green_add,perronGreen_eq_zero_of_isBarrier hΩ hb hp hξ hw,
    hBzero,zero_mul,add_zero]

theorem harmonicAt_regularizedGreen_of_notMem_tsupport {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hb : IsBounded Ω) {p z : ℂ} (hp : p∈Ω) (hz : z∈Ω)
    (B : ContDiffBump p) (hzB : z∉tsupport (B : ℂ→ℝ)) :
    HarmonicAt (regularizedGreen Ω p B) z := by
  have hzp : z≠p := by
    intro heq
    subst z
    apply hzB
    apply subset_tsupport
    change B p≠0
    rw [B.one_of_mem_closedBall (mem_closedBall_self B.rIn_pos.le)]
    norm_num
  have heq : regularizedGreen Ω p B=ᶠ[𝓝 z] perronGreen Ω p := by
    filter_upwards [(isClosed_tsupport (B : ℂ→ℝ)).isOpen_compl.mem_nhds hzB] with w hw
    rw [regularizedGreen_eq_green_add,image_eq_zero_of_notMem_tsupport hw,zero_mul,add_zero]
  exact (harmonicAt_congr_nhds heq).mpr
    (harmonicOnNhd_perronGreen hΩ hb hp z ⟨hz,hzp⟩)

theorem laplacian_regularizedGreen_eq_zero_of_notMem_tsupport {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hb : IsBounded Ω) {p z : ℂ} (hp : p∈Ω) (hz : z∈Ω)
    (B : ContDiffBump p) (hzB : z∉tsupport (B : ℂ→ℝ)) :
    Δ (regularizedGreen Ω p B) z=0 :=
  (harmonicAt_regularizedGreen_of_notMem_tsupport hΩ hb hp hz B hzB).2.self_of_nhds

#print axioms regularizedGreen_eq_green_add
#print axioms regularizedGreen_eventuallyEq_correction
#print axioms contDiffOn_regularizedGreen
#print axioms continuousOn_regularizedGreen
#print axioms regularizedGreen_eq_zero_frontier
#print axioms harmonicAt_regularizedGreen_of_notMem_tsupport
#print axioms laplacian_regularizedGreen_eq_zero_of_notMem_tsupport

end Cantor.Operators
