module

public import Cantor.InverseSpectral.DirectCauchy.OriginalBoundaryHarnack

/-! # Genuine bounded comparison outside a disk and a closed carrier

An actual logarithmic radial barrier dominates the bounded function on
a sufficiently large outer circle. Bounded maximum principles on actual
annular truncations followed by a zero-coefficient limit prove the
exterior comparison. No condition at planar infinity is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Metric Set Filter TauCeti InnerProductSpace
open scoped Topology

theorem bounded_harmonic_nonpos_on_exterior_disk {K : Set ℂ} (hK : IsClosed K)
    {R : ℝ} (hR : 0 < R) {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u ({z : ℂ | R < ‖z‖} \ K))
    (hc : ContinuousOn u {z : ℂ | R ≤ ‖z‖})
    {M : ℝ} (hbound : ∀z : ℂ, R ≤ ‖z‖ → u z ≤ M)
    (hinner : ∀z : ℂ, ‖z‖=R → u z ≤ 0)
    (hcarrier : ∀z ∈ K, R ≤ ‖z‖ → u z ≤ 0) :
    ∀z : ℂ, R ≤ ‖z‖ → u z ≤ 0 := by
  intro z hzn
  by_cases hzR : ‖z‖=R
  · exact hinner z hzR
  by_cases hzK : z ∈ K
  · exact hcarrier z hzK hzn
  have hzRlt : R < ‖z‖ := lt_of_le_of_ne hzn (Ne.symm hzR)
  have heps (ε : ℝ) (hε : 0 < ε) : u z ≤ ε*(Real.log ‖z‖-Real.log R) := by
    let A : ℝ := Real.exp (M/ε+Real.log R)
    have hA : 0 < A := Real.exp_pos _
    have hlarge (w : ℂ) (hw : A ≤ ‖w‖) : M ≤ ε*(Real.log ‖w‖-Real.log R) := by
      have h := Real.log_le_log hA hw
      rw [show Real.log A=M/ε+Real.log R from Real.log_exp _] at h
      have hd : M/ε ≤ Real.log ‖w‖-Real.log R := by linarith
      have hm := (div_le_iff₀ hε).mp hd
      simpa only [mul_comm] using hm
    let S : ℝ := max (A+1) (‖z‖+1)
    let Ω : Set ℂ := ball 0 S \ (closedBall 0 R ∪ K)
    have ho : IsOpen Ω := isOpen_ball.sdiff (isClosed_closedBall.union hK)
    have hb : IsBounded Ω := isBounded_ball.subset sdiff_subset
    have hΩout : Ω ⊆ {w : ℂ | R < ‖w‖} \ K := by
      intro w hw
      have hn := not_or.mp hw.2
      refine ⟨?_,hn.2⟩
      change R < ‖w‖
      simpa only [mem_closedBall_zero_iff,not_le] using! hn.1
    have hcΩ : closure Ω ⊆ {w : ℂ | R ≤ ‖w‖} :=
      closure_minimal (fun w hw => by
        change R ≤ ‖w‖
        exact (hΩout hw).1.le) (isClosed_le continuous_const continuous_norm)
    have hzΩ : z ∈ Ω := by
      refine ⟨?_,not_or.mpr ⟨?_,hzK⟩⟩
      · rw [mem_ball_zero_iff]
        exact lt_of_lt_of_le (by linarith : ‖z‖ < ‖z‖+1) (le_max_right _ _)
      · simpa only [mem_closedBall_zero_iff,not_le] using hzRlt
    have hg : HarmonicOnNhd (fun w : ℂ => ε*(Real.log ‖w‖-Real.log R)) Ω := by
      have hlog : HarmonicOnNhd (fun w : ℂ => Real.log ‖w‖) Ω := by
        intro w hw
        have hw0 : w ≠ 0 := by
          intro heq
          have h : R < ‖w‖ := (hΩout hw).1
          rw [heq,norm_zero] at h
          linarith
        simpa only [sub_zero] using!
          harmonicAt_log_norm_sub_of_finrank_eq_two (E:=ℂ) (by simp) hw0
      have ht : HarmonicOnNhd (ε • ((fun w : ℂ => Real.log ‖w‖)-(fun _ => Real.log R))) Ω :=
        (hlog.sub (harmonicOnNhd_const _)).const_smul
      simpa only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul] using! ht
    have hgc : ContinuousOn (fun w : ℂ => ε*(Real.log ‖w‖-Real.log R)) (closure Ω) := by
      intro w hw
      have hw0 : ‖w‖ ≠ 0 := ne_of_gt (hR.trans_le (hcΩ hw))
      have hL : ContinuousAt (fun x : ℂ => Real.log ‖x‖-Real.log R) w :=
        (continuous_norm.continuousAt.log hw0).sub continuousAt_const
      have hB : ContinuousAt (fun x : ℂ => ε*(Real.log ‖x‖-Real.log R)) w :=
        continuousAt_const.mul hL
      exact hB.continuousWithinAt
    have hfront : ∀w ∈ frontier Ω, u w ≤ ε*(Real.log ‖w‖-Real.log R) := by
      intro w hw
      have hwn : R ≤ ‖w‖ := hcΩ (frontier_subset_closure hw)
      have hg0 : 0 ≤ ε*(Real.log ‖w‖-Real.log R) :=
        mul_nonneg hε.le (sub_nonneg.mpr (Real.log_le_log hR hwn))
      by_cases hwK : w ∈ K
      · exact (hcarrier w hwK hwn).trans hg0
      by_cases hwR : ‖w‖ ≤ R
      · exact (hinner w (le_antisymm hwR hwn)).trans hg0
      have hnot : w ∉ Ω := (ho.frontier_eq.subset hw).2
      have hS : S ≤ ‖w‖ := by
        by_contra! hlt
        exact hnot ⟨mem_ball_zero_iff.mpr hlt,
          not_or.mpr ⟨by simpa only [mem_closedBall_zero_iff] using hwR,hwK⟩⟩
      have hAw : A ≤ ‖w‖ := by have h := le_max_left (A+1) (‖z‖+1); linarith
      exact (hbound w hwn).trans (hlarge w hAw)
    exact (hu.mono hΩout).subharmonicOn.le_of_le_frontier ho hb (hc.mono hcΩ) hg hgc hfront
      z (subset_closure hzΩ)
  have hlim : Tendsto (fun ε : ℝ => ε*(Real.log ‖z‖-Real.log R)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq,zero_mul] using!
      ((continuous_id.mul_const (Real.log ‖z‖-Real.log R)).tendsto (0 : ℝ)).mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact heps ε hε

#print axioms bounded_harmonic_nonpos_on_exterior_disk

end Cantor.InverseSpectral.DirectCauchy
