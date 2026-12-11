module

public import Cantor.Operators.FiniteDenjoyGreenLimit
public import Cantor.InverseSpectral.HomogeneousPW.GlobalDenjoyBarrier

/-! # Genuine local barrier control for cut-ball harmonic functions

The compact outer sphere has a positive minimum of the actual global
barrier. This converts an actual bounded outer boundary value and zero
carrier values into a uniform local comparison with that barrier.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open Cantor.Operators
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem cutBall_barrier_control {ξ : ℂ} (hξ : ξ∈D.complexFiniteBands) {r : ℝ} (hr : 0<r) :
    ∃W : ℂ→ℝ,Continuous W ∧ W ξ=0 ∧ (∀z,0≤W z) ∧
      ∃m>0,∀ {u : ℂ→ℝ} {M : ℝ},0≤M→
        HarmonicOnNhd u (ball ξ r\D.complexFiniteBands)→
        ContinuousOn u (closure (ball ξ r\D.complexFiniteBands))→
        (∀z∈frontier (ball ξ r\D.complexFiniteBands),z∈D.complexFiniteBands→u z≤0)→
        (∀z∈frontier (ball ξ r\D.complexFiniteBands),z∈sphere ξ r→u z≤M)→
        ∀z∈closure (ball ξ r\D.complexFiniteBands),u z≤(M/m)*W z := by
  obtain ⟨W,hWc,hWbar,hWbound,hWpos⟩ := D.exists_global_denjoy_barrier hξ
  obtain ⟨m,hm,hmW⟩ := (isCompact_sphere ξ r).exists_forall_le' hWc.continuousOn
    (fun z hz=>hWpos z (by
      intro h
      subst z
      have heq : 0=r := by simpa only [mem_sphere,dist_self] using hz
      linarith))
  refine ⟨W,hWc,hWbar.apply_self,fun z=>(hWbound z).1,m,hm,?_⟩
  intro u M hM hu huc hcarrier hsphere z hz
  let U : Set ℂ := ball ξ r\D.complexFiniteBands
  have ho : IsOpen U := isOpen_ball.sdiff D.isClosed_complexFiniteBands
  have hb : IsBounded U := isBounded_ball.subset diff_subset
  have hC : 0≤M/m := div_nonneg hM hm.le
  have hneg : SubharmonicOn (-(fun z=>(M/m)*W z)) U := by
    have hinc : U⊆D.complexFiniteBandsᶜ := fun z hz=>hz.2
    have hh := (hWbar.subharmonicOn_neg.mono hinc).const_smul hC
    convert! hh using 1
    funext w
    simp only [Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
    ring
  apply SubharmonicOn.le_of_le_frontier_of_subharmonicOn_neg ho hb hu.subharmonicOn huc hneg
    (continuous_const.mul hWc).continuousOn ?_ z hz
  intro w hw
  by_cases hwE : w∈D.complexFiniteBands
  · exact (hcarrier w hw hwE).trans (mul_nonneg hC (hWbound w).1)
  · have hwball : w∈closedBall ξ r :=
      closure_ball_subset_closedBall (closure_mono diff_subset (frontier_subset_closure hw))
    have hwout : w∉ball ξ r := fun hwin=>(ho.frontier_eq.subset hw).2 ⟨hwin,hwE⟩
    have hwsphere : w∈sphere ξ r :=
      mem_sphere.mpr (le_antisymm (mem_closedBall.mp hwball) (not_lt.mp hwout))
    apply (hsphere w hw hwsphere).trans
    have hbound := hmW w hwsphere
    have hscaled := mul_le_mul_of_nonneg_left hbound hC
    have heq : (M/m)*m=M := by field_simp [hm.ne']
    rwa [heq] at hscaled

#print axioms cutBall_barrier_control

end Cantor.InverseSpectral.Realization.FiniteGapData
