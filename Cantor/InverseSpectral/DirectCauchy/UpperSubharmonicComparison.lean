module

public import Cantor.InverseSpectral.DirectCauchy.HolomorphicNormPower
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic

/-! # Bounded subharmonic comparison on the genuine upper half-plane

The explicit harmonic barrier log(norm(z+i)) is nonnegative on the
upper half-plane and grows at every planar infinity approach. Bounded
half-disk comparison with actual eventual real-boundary inequalities
then removes any boundary assumption at infinity by sending the barrier
coefficient to zero.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti UpperHalfPlane
open scoped Topology

def upperLogBarrier (z : ℂ) : ℝ := Real.log ‖z+I‖

theorem upperLogBarrier_harmonicAt {z : ℂ} (hz : 0≤z.im) : HarmonicAt upperLogBarrier z := by
  apply (analyticAt_id.add analyticAt_const).harmonicAt_log_norm
  intro heq
  change z+Complex.I=0 at heq
  have hi := congrArg Complex.im heq
  simp only [add_im,Complex.I_im,zero_im] at hi
  linarith

theorem upperLogBarrier_nonneg {z : ℂ} (hz : 0≤z.im) : 0≤upperLogBarrier z := by
  apply Real.log_nonneg
  have hn := Complex.abs_im_le_norm (z+I)
  have hi : 0≤(z+I).im := by simp only [add_im,Complex.I_im];linarith
  rw [abs_of_nonneg hi] at hn
  simp only [add_im,Complex.I_im] at hn
  linarith

theorem upperLogBarrier_tendsto_atTop : Tendsto upperLogBarrier (cobounded ℂ) atTop := by
  apply Filter.tendsto_atTop.mpr
  intro B
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (Real.exp B+1)] with z hz
  have htri : ‖z‖≤‖z+I‖+1 := by
    have ht := norm_add_le (z+I) (-I)
    simpa only [add_neg_cancel_right,norm_neg,norm_I] using ht
  have hb : Real.exp B≤‖z+I‖ := by linarith
  exact (Real.le_log_iff_exp_le ((Real.exp_pos B).trans_le hb)).mpr hb

theorem bounded_subharmonic_upperHalfPlane_comparison {u V : ℂ→ℝ} {M : ℝ}
    (hu : SubharmonicOn u upperHalfPlaneSet)
    (hub : ∀z∈upperHalfPlaneSet,u z≤M)
    (hV : HarmonicOnNhd V upperHalfPlaneSet) (hV0 : ∀z∈upperHalfPlaneSet,0≤V z)
    (htrace : ∀x : ℝ,∀e : ℝ,0<e →
      ∀ᶠz in 𝓝[upperHalfPlaneSet] (x:ℂ),u z≤V z+e) :
    ∀p∈upperHalfPlaneSet,u p≤V p := by
  intro p hp
  have hdelta (delta : ℝ) (hd : 0<delta) : u p≤V p+delta*upperLogBarrier p := by
    obtain ⟨R0,_,hR0⟩ := (Filter.hasBasis_cobounded_norm (E:=ℂ)).mem_iff.mp
      (upperLogBarrier_tendsto_atTop.eventually_ge_atTop (M/delta))
    let R : ℝ := max R0 (‖p‖+1)
    let D : Set ℂ := ball 0 R∩upperHalfPlaneSet
    have hD : IsOpen D := isOpen_ball.inter isOpen_upperHalfPlaneSet
    have hsub : D⊆upperHalfPlaneSet := inter_subset_right
    have hpD : p∈D := ⟨mem_ball_zero_iff.mpr
      ((by linarith : ‖p‖<‖p‖+1).trans_le (le_max_right _ _)),hp⟩
    let W : ℂ→ℝ := fun z => V z+delta*upperLogBarrier z
    have hbarrier : HarmonicOnNhd upperLogBarrier upperHalfPlaneSet :=
      fun z hz => upperLogBarrier_harmonicAt hz.le
    have hWh : HarmonicOnNhd W upperHalfPlaneSet :=
      hV.add hbarrier.const_smul
    apply SubharmonicOn.le_of_forall_frontier_eventually_le hD
      (isBounded_ball.subset inter_subset_left) (hu.mono hsub)
      (hWh.neg.subharmonicOn.mono hsub) ?_ p hpD
    intro xi hxi e he
    have hclosed : IsClosed {z : ℂ|0≤z.im} := isClosed_le continuous_const continuous_im
    have hcl : closure D⊆{z : ℂ|0≤z.im} := by
      apply closure_minimal ?_ hclosed
      intro z hz
      change 0≤z.im
      exact hz.2.le
    have hxi0 : 0≤xi.im := hcl (frontier_subset_closure hxi)
    by_cases hxiReal : xi.im=0
    · have hreal : (xi.re:ℂ)=xi := by apply Complex.ext <;> simp [hxiReal]
      have ht := htrace xi.re e he
      rw [hreal] at ht
      filter_upwards [ht.filter_mono (nhdsWithin_mono xi hsub),self_mem_nhdsWithin] with z hz hzD
      have hb := mul_nonneg hd.le (upperLogBarrier_nonneg (hsub hzD).le)
      change u z≤V z+delta*upperLogBarrier z+e
      linarith
    · have hnot : xi∉D := (hD.frontier_eq.subset hxi).2
      have hRxi : R≤‖xi‖ := by
        by_contra hn
        exact hnot ⟨mem_ball_zero_iff.mpr (lt_of_not_ge hn),lt_of_le_of_ne hxi0 (Ne.symm hxiReal)⟩
      have hlarge : M≤delta*upperLogBarrier xi := by
        have ht := hR0 ((le_max_left R0 (‖p‖+1)).trans hRxi)
        exact (div_le_iff₀ hd).mp ht |>.trans_eq (mul_comm _ _)
      have hc : ContinuousAt (fun z => delta*upperLogBarrier z) xi :=
        continuousAt_const.mul (upperLogBarrier_harmonicAt hxi0).1.continuousAt
      have hct : Tendsto (fun z => delta*upperLogBarrier z) (𝓝[D] xi)
          (𝓝 (delta*upperLogBarrier xi)) := hc.tendsto.mono_left nhdsWithin_le_nhds
      have ht := hct.eventually
        (lt_mem_nhds (show M-e<delta*upperLogBarrier xi by linarith))
      filter_upwards [ht,self_mem_nhdsWithin] with z hz hzD
      have huM := hub z (hsub hzD)
      have hVnn := hV0 z (hsub hzD)
      change u z≤V z+delta*upperLogBarrier z+e
      linarith
  have ht : Tendsto (fun delta : ℝ => V p+delta*upperLogBarrier p) (𝓝[>] 0) (𝓝 (V p)) := by
    have hid : Tendsto (fun delta : ℝ => delta) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul,add_zero] using tendsto_const_nhds.add (hid.mul_const (upperLogBarrier p))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with delta hd
  exact hdelta delta hd

#print axioms upperLogBarrier_harmonicAt
#print axioms upperLogBarrier_nonneg
#print axioms upperLogBarrier_tendsto_atTop
#print axioms bounded_subharmonic_upperHalfPlane_comparison

end Cantor.InverseSpectral.DirectCauchy
