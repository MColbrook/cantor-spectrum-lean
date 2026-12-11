module

public import TauCeti.Analysis.PDE.Perron.Barrier
public import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Topology.MetricSpace.Bounded
import all Mathlib.Basic.Complex.Basic

/-! # Constructed planar Perron Green function on an actual bounded open set

The regular part is the canonical Perron solution for the actual boundary
data log‖z-p‖. Its boundedness and Perron-family nonemptiness are proved
from the pole being interior. Values at the pole use Lean's totalized log;
Green-function assertions are made away from the pole, or for the regular
part after logarithmic cancellation. No Green existence is assumed.

Perron's harmonicity and barrier boundary convergence are reused from the
pinned Tau Ceti library, with their actual data hypotheses discharged.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti
open scoped Topology

def poleLog (p z : ℂ) : ℝ := Real.log ‖z-p‖

def perronGreen (Ω : Set ℂ) (p z : ℂ) : ℝ :=
  perronSolution Ω (poleLog p) z-poleLog p z

theorem continuousAt_poleLog {p z : ℂ} (h : z≠p) : ContinuousAt (poleLog p) z :=
  ((continuousAt_id.sub_const p).norm.log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)))

theorem continuousOn_poleLog_frontier {Ω : Set ℂ} (hΩ : IsOpen Ω) {p : ℂ} (hp : p∈Ω) :
    ContinuousOn (poleLog p) (frontier Ω) := by
  intro z hz
  apply (continuousAt_poleLog ?_).continuousWithinAt
  intro heq
  subst z
  exact (hΩ.frontier_eq.subset hz).2 hp

theorem isBounded_poleLog_frontier {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {p : ℂ} (hp : p∈Ω) : IsBounded (poleLog p '' frontier Ω) :=
  (hb.isCompact_frontier.image_of_continuousOn (continuousOn_poleLog_frontier hΩ hp)).isBounded

theorem harmonicOnNhd_perronPoleLog {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {p : ℂ} (hp : p∈Ω) : HarmonicOnNhd (perronSolution Ω (poleLog p)) Ω := by
  have hg := isBounded_poleLog_frontier hΩ hb hp
  exact harmonicOnNhd_perronSolution hΩ hb hg.bddAbove (perronFamily_nonempty hg.bddBelow)

theorem harmonicOnNhd_perronGreen {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {p : ℂ} (hp : p∈Ω) : HarmonicOnNhd (perronGreen Ω p) (Ω\{p}) := by
  intro z hz
  exact (harmonicOnNhd_perronPoleLog hΩ hb hp z hz.1).sub
    (harmonicAt_log_norm_sub_of_finrank_eq_two (by simp) (show z≠p from hz.2))

/-- The singularity has exactly coefficient -1 multiplying log distance:
the regular part has its actual finite Perron value as the limit. -/
theorem tendsto_perronGreen_add_log {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {p : ℂ} (hp : p∈Ω) :
    Tendsto (fun z : ℂ=>perronGreen Ω p z+Real.log ‖z-p‖) (𝓝 p)
      (𝓝 (perronSolution Ω (poleLog p) p)) := by
  simpa only [perronGreen,poleLog,sub_add_cancel] using
    (harmonicOnNhd_perronPoleLog hΩ hb hp p hp).1.continuousAt.tendsto

/-- Actual regular boundary points have zero Green limit. A barrier is a
proved superharmonic function, not an unverified regularity certificate. -/
theorem tendsto_perronGreen_of_isBarrier {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {p ξ : ℂ} (hp : p∈Ω) (hξ : ξ∈frontier Ω) {w : ℂ→ℝ} (hw : IsBarrier Ω ξ w) :
    Tendsto (perronGreen Ω p) (𝓝[closure Ω] ξ) (𝓝 0) := by
  have hξp : ξ≠p := by
    intro heq
    subst ξ
    exact (hΩ.frontier_eq.subset hξ).2 hp
  have hlim := (tendsto_perronSolution_of_isBarrier hΩ hb
    (isBounded_poleLog_frontier hΩ hb hp) hw
      (continuousOn_poleLog_frontier hΩ hp ξ hξ)).sub
    ((continuousAt_poleLog hξp).tendsto.mono_left nhdsWithin_le_nhds)
  change Tendsto (fun z : ℂ=>perronSolution Ω (poleLog p) z-poleLog p z) _ _
  simpa only [sub_self] using hlim

theorem perronGreen_eq_zero_of_isBarrier {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {p ξ : ℂ} (hp : p∈Ω) (hξ : ξ∈frontier Ω) {w : ℂ→ℝ} (hw : IsBarrier Ω ξ w) :
    perronGreen Ω p ξ=0 := by
  rw [perronGreen,perronSolution_eq_of_isBarrier hΩ hb
    (isBounded_poleLog_frontier hΩ hb hp) hw
      (continuousOn_poleLog_frontier hΩ hp ξ hξ) (frontier_subset_closure hξ),sub_self]

#print axioms continuousAt_poleLog
#print axioms continuousOn_poleLog_frontier
#print axioms isBounded_poleLog_frontier
#print axioms harmonicOnNhd_perronPoleLog
#print axioms harmonicOnNhd_perronGreen
#print axioms tendsto_perronGreen_add_log
#print axioms tendsto_perronGreen_of_isBarrier
#print axioms perronGreen_eq_zero_of_isBarrier

end Cantor.Operators


