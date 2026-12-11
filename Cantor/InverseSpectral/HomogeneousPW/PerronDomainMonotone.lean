module

public import Cantor.InverseSpectral.HomogeneousPW.DenjoyClosure
public import Mathlib.Topology.Piecewise

/-! # Genuine monotonicity of finite Denjoy harmonic allocations under exhaustion

A Perron competitor on the smaller ball is replaced by its positive
part and extended by zero. The actual outer boundary data is zero once
the allocation lies inside that ball. Continuity and subharmonicity of
the glued function are proved, including at the circular interface.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology Filter
open scoped Topology

def positiveBallExtension (v : ℂ→ℝ) (R : ℝ) : ℂ→ℝ := by
  classical
  exact (ball (0:ℂ) R).piecewise (fun z=>max (v z) 0) (fun _=>0)

theorem positiveBallExtension_nonneg (v : ℂ→ℝ) (R : ℝ) (z : ℂ) :
    0≤positiveBallExtension v R z := by
  classical
  by_cases hz : z∈ball (0:ℂ) R <;> simp only [positiveBallExtension,Set.piecewise]
  · rw [if_pos hz]
    exact le_max_right _ _
  · rw [if_neg hz]

end Cantor.InverseSpectral.HomogeneousPW

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology Filter
open Cantor.InverseSpectral.HomogeneousPW
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem positiveBallExtension_mem_perronFamily {R S : ℝ} (hR : 0<R) (hRS : R≤S)
    {A : Set ℝ} (hAin : realBoundarySet A⊆ball (0:ℂ) R) {v : ℂ→ℝ}
    (hv : v∈perronFamily (D.boundedDenjoyDomain R) ((realBoundarySet A).indicator (fun _=>1))) :
    positiveBallExtension v R∈perronFamily (D.boundedDenjoyDomain S)
      ((realBoundarySet A).indicator (fun _=>1)) := by
  classical
  rw [mem_perronFamily] at hv ⊢
  have hzero (z : ℂ) (hz : z∈sphere (0:ℂ) R) : max (v z) 0=0 := by
    have hbound := hv.2.2 z (D.sphere_mem_frontier_boundedDenjoyDomain hR hz)
    have hzA : z∉realBoundarySet A := fun h=>not_lt_of_ge (mem_sphere.mp hz).ge (mem_ball.mp (hAin h))
    rw [Set.indicator_of_notMem hzA] at hbound
    exact max_eq_right hbound
  have hvc : ContinuousOn (fun z=>max (v z) 0) (closedBall (0:ℂ) R) := by
    rw [←D.closure_boundedDenjoyDomain hR]
    exact hv.2.1.sup continuousOn_const
  have hwc : Continuous (positiveBallExtension v R) := by
    rw [←continuousOn_univ]
    apply ContinuousOn.piecewise
    · intro z hz
      apply hzero
      simpa only [frontier_ball _ hR.ne'] using hz.2
    · apply hvc.mono
      intro z hz
      simpa only [closure_ball (0:ℂ) hR.ne'] using hz.2
    · exact continuousOn_const
  have hws : SubharmonicOn (positiveBallExtension v R) (D.boundedDenjoyDomain S) := by
    refine ⟨hwc.continuousOn,?_⟩
    intro z hz
    by_cases hzR : z∈ball (0:ℂ) R
    · have hlocal : SubharmonicOn (fun z=>max (v z) 0)
          (D.boundedDenjoyDomain S∩ball (0:ℂ) R) :=
        (hv.1.sup (harmonicOnNhd_const 0).subharmonicOn (D.isOpen_boundedDenjoyDomain R)).mono
          (fun w hw=>⟨hw.2,hw.1.2⟩)
      have hglue : SubharmonicOn (positiveBallExtension v R)
          (D.boundedDenjoyDomain S∩ball (0:ℂ) R) := hlocal.congr ((D.isOpen_boundedDenjoyDomain S).inter isOpen_ball)
        (fun w hw=>by simp only [positiveBallExtension,Set.piecewise,if_pos hw.2])
      exact hglue.frequently_le_setAverage z ⟨hz,hzR⟩
    · apply (harmonicOnNhd_const 0).subharmonicOn.frequently_le_setAverage_of_le
        (D.isOpen_boundedDenjoyDomain S) hwc.continuousOn (fun w _=>positiveBallExtension_nonneg v R w) hz
      simp only [positiveBallExtension,Set.piecewise,if_neg hzR]
  refine ⟨hws,hwc.continuousOn,?_⟩
  intro z hz
  by_cases hzR : z∈ball (0:ℂ) R
  · have hzS : z∈ball (0:ℂ) S := ball_subset_ball hRS hzR
    have hzK : z∈D.complexFiniteBands := by
      by_contra hn
      exact ((D.isOpen_boundedDenjoyDomain S).frontier_eq.subset hz).2 ⟨hzS,hn⟩
    have hzfr : z∈frontier (D.boundedDenjoyDomain R) := by
      rw [(D.isOpen_boundedDenjoyDomain R).frontier_eq,D.closure_boundedDenjoyDomain hR]
      exact ⟨ball_subset_closedBall hzR,fun h=>h.2 hzK⟩
    simp only [positiveBallExtension,Set.piecewise,if_pos hzR]
    exact max_le (hv.2.2 z hzfr) (Set.indicator_nonneg (fun _ _=>zero_le_one) z)
  · simp only [positiveBallExtension,Set.piecewise,if_neg hzR]
    exact Set.indicator_nonneg (fun _ _=>zero_le_one) z

theorem boundedDenjoyPerron_mono_radius {R S : ℝ} (hR : 0<R) (hRS : R≤S)
    {A : Set ℝ} (hAin : realBoundarySet A⊆ball (0:ℂ) R) {z : ℂ}
    (hz : z∈D.boundedDenjoyDomain R) : D.boundedDenjoyPerron R A z≤D.boundedDenjoyPerron S A z := by
  classical
  apply perronSolution_le_of_forall_le ⟨_,zero_mem_indicator_perronFamily _ _⟩
  intro v hv
  have hw := D.positiveBallExtension_mem_perronFamily hR hRS hAin hv
  have hzS : z∈D.boundedDenjoyDomain S := ⟨ball_subset_ball hRS hz.1,hz.2⟩
  have hle := le_perronSolution (D.isOpen_boundedDenjoyDomain S) (D.isBounded_boundedDenjoyDomain S)
    (indicator_bddAbove _ _) hw (subset_closure hzS)
  apply (show v z≤positiveBallExtension v R z from ?_).trans hle
  simp only [positiveBallExtension,Set.piecewise,if_pos hz.1]
  exact le_max_left _ _

#print axioms positiveBallExtension_mem_perronFamily
#print axioms boundedDenjoyPerron_mono_radius

end Cantor.InverseSpectral.Realization.FiniteGapData
