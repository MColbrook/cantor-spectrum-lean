module

public import Cantor.InverseSpectral.HomogeneousPW.PositiveBallPasting
public import Cantor.InverseSpectral.HomogeneousPW.PerronExhaustion

/-! # Genuine global barriers at every finite-band carrier point

A bounded-domain continuum barrier is positive on the compact outer
circle. After division by a positive lower bound there, its minimum
with one extends by one outside the ball. Circular pasting proves the
result is superharmonic on the entire unbounded Denjoy domain.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology Filter
open Cantor.InverseSpectral.HomogeneousPW
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem exists_global_denjoy_barrier {ξ : ℂ} (hξ : ξ∈D.complexFiniteBands) :
    ∃W : ℂ→ℝ,Continuous W ∧ IsBarrier D.complexFiniteBandsᶜ ξ W ∧
      (∀z,0≤W z ∧ W z≤1) ∧ (∀z,z≠ξ→0<W z) := by
  classical
  let R : ℝ:=‖ξ‖+1
  have hR : 0<R := by dsimp [R]; positivity
  have hξR : ξ∈ball (0:ℂ) R := by rw [mem_ball_zero_iff]; dsimp [R]; linarith
  have hξfr : ξ∈frontier (D.boundedDenjoyDomain R) := by
    rw [(D.isOpen_boundedDenjoyDomain R).frontier_eq,D.closure_boundedDenjoyDomain hR]
    exact ⟨ball_subset_closedBall hξR,fun h=>h.2 hξ⟩
  obtain ⟨w,hw⟩:=D.boundedDenjoyDomain_barriers R ξ hξfr
  have hwc : ContinuousOn w (closedBall (0:ℂ) R) := by
    simpa only [D.closure_boundedDenjoyDomain hR] using hw.continuousOn
  have hwnonneg (z : ℂ) (hz : z∈closedBall (0:ℂ) R) : 0≤w z := by
    by_cases heq : z=ξ
    · simp only [heq,hw.apply_self,le_refl]
    · exact (hw.pos z (by rwa [D.closure_boundedDenjoyDomain hR]) heq).le
  obtain ⟨m,hm,hmw⟩:=(isCompact_sphere (0:ℂ) R).exists_forall_le'
    (hwc.mono sphere_subset_closedBall) (fun z hz=>hw.pos z
      (by rw [D.closure_boundedDenjoyDomain hR]; exact sphere_subset_closedBall hz)
      (by intro heq; subst z; exact not_lt_of_ge (mem_sphere.mp hz).ge (mem_ball.mp hξR)))
  let v : ℂ→ℝ:=fun z=>1-w z/m
  have hvc : ContinuousOn (fun z=>max (v z) 0) (closedBall (0:ℂ) R) :=
    (continuousOn_const.sub (hwc.div_const m)).sup continuousOn_const
  have hzero (z : ℂ) (hz : z∈sphere (0:ℂ) R) : max (v z) 0=0 := by
    apply max_eq_right
    dsimp [v]
    have hdiv : 1≤w z/m := (le_div_iff₀ hm).mpr (by simpa using hmw z hz)
    linarith
  have hΩ : IsOpen D.complexFiniteBandsᶜ:=D.isClosed_complexFiniteBands.isOpen_compl
  have hv : SubharmonicOn v (D.complexFiniteBandsᶜ∩ball (0:ℂ) R) := by
    have heq : D.complexFiniteBandsᶜ∩ball (0:ℂ) R=D.boundedDenjoyDomain R := by
      ext z; simp only [boundedDenjoyDomain,mem_inter_iff,mem_compl_iff,mem_diff]; tauto
    rw [heq]
    have hh:=(hw.subharmonicOn_neg.const_smul (show 0≤1/m by positivity)).sub_harmonicOnNhd
      (harmonicOnNhd_const (-1:ℝ)) (D.isOpen_boundedDenjoyDomain R)
    convert hh using 1
    ext z
    simp only [v,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
    ring
  let W : ℂ→ℝ:=fun z=>1-positiveBallExtension v R z
  have hWc : Continuous W:=continuous_const.sub (continuous_positiveBallExtension hR hvc hzero)
  have hWs : SubharmonicOn (-W) D.complexFiniteBandsᶜ := by
    have hh:=(subharmonicOn_positiveBallExtension hR hΩ hv hvc hzero).sub_harmonicOnNhd
      (harmonicOnNhd_const (1:ℝ)) hΩ
    convert hh using 1
    ext z
    simp only [W,Pi.sub_apply,Pi.neg_apply]
    ring
  have hWξ : W ξ=0 := by simp only [W,positiveBallExtension,Set.piecewise,if_pos hξR,v,hw.apply_self,zero_div,sub_zero,max_eq_left zero_le_one,sub_self]
  have hWpos (z : ℂ) (hne : z≠ξ) : 0<W z := by
    by_cases hz : z∈ball (0:ℂ) R
    · have hwp : 0<w z:=hw.pos z (by rw [D.closure_boundedDenjoyDomain hR]; exact ball_subset_closedBall hz) hne
      simp only [W,positiveBallExtension,Set.piecewise,if_pos hz]
      apply sub_pos.mpr
      rw [max_lt_iff]
      exact ⟨by dsimp [v]; linarith [div_pos hwp hm],zero_lt_one⟩
    · simp only [W,positiveBallExtension,Set.piecewise,if_neg hz,sub_zero,zero_lt_one]
  have hWbounds (z : ℂ) : 0≤W z ∧ W z≤1 := by
    constructor
    · by_cases heq : z=ξ
      · simp only [heq,hWξ,le_refl]
      · exact (hWpos z heq).le
    · dsimp [W]
      linarith [positiveBallExtension_nonneg v R z]
  exact ⟨W,hWc,⟨hWs,hWc.continuousOn,hWξ,fun z _ hne=>hWpos z hne⟩,hWbounds,hWpos⟩

#print axioms exists_global_denjoy_barrier

end Cantor.InverseSpectral.Realization.FiniteGapData
