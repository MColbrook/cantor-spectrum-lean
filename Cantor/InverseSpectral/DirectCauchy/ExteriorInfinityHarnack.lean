module

public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasurePoint
public import TauCeti.Analysis.PDE.Harnack.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.RemovableSingularity
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Comp
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Cantor.InverseSpectral.HomogeneousPW.HarmonicComposition

/-! # A genuine universal comparison between an exterior anchor and infinity

Inversion carries the actual exterior harmonic function to a punctured
three-quarter disk. Its actual infinity limit removes the puncture by
the canonical harmonic removable-singularity theorem. Ordinary Harnack
on a fixed compact subdisk then compares the actual value at -2 with
that actual infinity limit, uniformly over all carrier data.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti
open scoped Topology

theorem exists_uniform_exterior_infinity_harnack :
    ∃C : ℝ,1≤C ∧ ∀H : ℂ→ℝ,∀L : ℝ,
      HarmonicOnNhd H (closedBall (0:ℂ) 1)ᶜ → (∀z,0≤H z) →
      Tendsto H (cobounded ℂ) (𝓝 L) →
      H (-2)≤C*L ∧ L≤C*H (-2) := by
  have hsub : closedBall (0:ℂ) (1/2)⊆ball (0:ℂ) (3/4) :=
    closedBall_subset_ball (by norm_num)
  obtain ⟨C0,hC0,hbound⟩ := (isCompact_closedBall (0:ℂ) (1/2)).harnack_inequality
    isOpen_ball (convex_ball (0:ℂ) (3/4)).isPreconnected hsub
  refine ⟨C0+1,by linarith,?_⟩
  intro H L hH hH0 hHL
  let V0 : ℂ→ℝ := fun w => H (w⁻¹)
  let V : ℂ→ℝ := Function.update V0 0 L
  have hpunct : HarmonicOnNhd V0 (ball (0:ℂ) (3/4)\{0}) := by
    intro w hw
    have hw0 : w≠0 := hw.2
    have hwn : 0<‖w‖ := norm_pos_iff.mpr hw0
    have hwlt : ‖w‖<(3/4:ℝ) := mem_ball_zero_iff.mp hw.1
    have hi : 1<‖w⁻¹‖ := by
      rw [norm_inv,inv_eq_one_div,lt_div_iff₀ hwn,one_mul]
      linarith
    have hout : w⁻¹∈(closedBall (0:ℂ) 1)ᶜ := by
      simpa only [mem_compl_iff,mem_closedBall_zero_iff,not_le] using! hi
    exact HomogeneousPW.harmonicAt_comp_analyticAt (hH _ hout) (analyticAt_id.inv hw0)
  have hVlim : Tendsto V0 (𝓝[≠] (0:ℂ)) (𝓝 L) := hHL.comp tendsto_inv₀_nhdsNE_zero
  have hVh : HarmonicOnNhd V (ball (0:ℂ) (3/4)) :=
    harmonicOnNhd_update_of_tendsto (by simp) (ball_mem_nhds _ (by norm_num)) hpunct hVlim
  have hL0 : 0≤L := ge_of_tendsto hHL (Eventually.of_forall hH0)
  have hV0 (w : ℂ) : 0≤V w := by
    by_cases hw : w=0
    · simpa [V,hw] using! hL0
    · simpa only [V,Function.update_of_ne hw,V0] using! hH0 (w⁻¹)
  have hzero : (0:ℂ)∈closedBall (0:ℂ) (1/2) := mem_closedBall_self (by norm_num)
  have hminus : (-1/2:ℂ)∈closedBall (0:ℂ) (1/2) := by norm_num [mem_closedBall_zero_iff]
  have hVzero : V 0=L := by simp [V]
  have hVminus : V (-1/2)=H (-2) := by
    rw [show V (-1/2)=V0 (-1/2) from Function.update_of_ne (by norm_num) _ _]
    dsimp only [V0]
    congr 1
    norm_num
  have hleft := hbound V hVh (fun w _ => hV0 w) (-1/2) hminus 0 hzero
  have hright := hbound V hVh (fun w _ => hV0 w) 0 hzero (-1/2) hminus
  rw [hVzero,hVminus] at hleft hright
  constructor
  · exact hleft.trans (by nlinarith)
  · exact hright.trans (by nlinarith [hH0 (-2)])

#print axioms exists_uniform_exterior_infinity_harnack

end Cantor.InverseSpectral.DirectCauchy
