module

public import Cantor.Operators.FiniteDenjoyGreenLimit
public import Cantor.Operators.RayGreenAtInfinity

/-! # The actual free slit-ray lower comparator for finite Denjoy Green functions

The explicit ray correction minus an arbitrary positive error is an
actual Perron subsolution on a sufficiently large bounded ray domain.
Its true zero ray boundary and planar decay discharge every boundary
inequality. Domain monotonicity and cofinal exhaustion prove the lower
bound without assuming an unbounded Green comparison principle.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped Topology

theorem rayGreen_sub_error_le_boundedGreen {B p R epsilon : ℝ} (hpB : p<B) (hepsilon : 0≤epsilon)
    (houter : ∀w : ℂ, R ≤ ‖w‖ → rayGreen B p w ≤ epsilon)
    (hp : (p:ℂ)∈ball (0:ℂ) R\realRay B) {z : ℂ} (hz : z∈ball (0:ℂ) R\realRay B) :
    rayGreen B p z-epsilon≤perronGreen (ball (0:ℂ) R\realRay B) (p:ℂ) z := by
  let Ω := ball (0:ℂ) R\realRay B
  have ho : IsOpen Ω := isOpen_ball.sdiff (isClosed_realRay B)
  have hb : IsBounded Ω := isBounded_ball.subset diff_subset
  have hinc : Ω⊆(realRay B)ᶜ := fun w hw=>hw.2
  have hfamily : (fun w=>rayGreenCorrection B p w-epsilon)∈perronFamily Ω (poleLog (p:ℂ)) := by
    rw [mem_perronFamily]
    refine ⟨?_,(continuous_rayGreenCorrection hpB).sub continuous_const |>.continuousOn,?_⟩
    · exact ((harmonicOnNhd_rayGreenCorrection hpB).mono hinc).sub
        (harmonicOnNhd_const epsilon) |>.subharmonicOn
    · intro w hw
      by_cases hwRay : w∈realRay B
      · have heq := rayGreen_eq_zero_of_mem_realRay hpB hwRay
        dsimp only [rayGreen] at heq
        linarith
      · have hwball : w∈closedBall (0:ℂ) R :=
          closure_ball_subset_closedBall (closure_mono diff_subset (frontier_subset_closure hw))
        have hwout : w∉ball (0:ℂ) R := fun hwin=>(ho.frontier_eq.subset hw).2 ⟨hwin,hwRay⟩
        have hnorm : R≤‖w‖ := by
          rw [mem_ball,dist_zero_right] at hwout
          exact not_lt.mp hwout
        have hbound := houter w hnorm
        dsimp only [rayGreen] at hbound
        linarith
  have hle := le_perronSolution ho hb (isBounded_poleLog_frontier ho hb hp).bddAbove hfamily (subset_closure hz)
  dsimp only [perronGreen,rayGreen]
  linarith

#print axioms rayGreen_sub_error_le_boundedGreen

end Cantor.Operators

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.Operators
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem negative_mem_unboundedDenjoyDomain {p : ℝ} (hp : p<0) :
    (p:ℂ)∈D.unboundedDenjoyDomain := by
  intro h
  exact (not_le_of_gt hp) h.2.1

theorem complexFiniteBands_subset_realRay_zero : D.complexFiniteBands⊆realRay 0 :=
  fun z hz=>⟨hz.1,hz.2.1⟩

theorem rayGreen_zero_le_finiteDenjoyGreen {p : ℝ} (hp : p<0) {z : ℂ} (hzp : z≠(p:ℂ)) :
    rayGreen 0 p z≤D.finiteDenjoyGreen p z := by
  classical
  have hpΩ := D.negative_mem_unboundedDenjoyDomain hp
  by_cases hzRay : z∈realRay 0
  · rw [rayGreen_eq_zero_of_mem_realRay hp hzRay]
    exact D.finiteDenjoyGreen_nonneg hpΩ z
  · apply le_of_forall_pos_le_add
    intro epsilon hepsilon
    have hlim := tendsto_rayGreen_cobounded hp
    have houter := (tendsto_order.mp hlim).2 epsilon hepsilon
    rw [hasBasis_cobounded_norm.eventually_iff] at houter
    obtain ⟨A,-,hA⟩ := houter
    let R := |A|+‖(p:ℂ)‖+‖z‖+1
    have hAR : A<R := by dsimp [R];linarith [le_abs_self A,norm_nonneg (p:ℂ),norm_nonneg z]
    have hpR : ‖(p:ℂ)‖<R := by dsimp [R];linarith [abs_nonneg A,norm_nonneg z]
    have hzR : ‖z‖<R := by dsimp [R];linarith [abs_nonneg A,norm_nonneg (p:ℂ)]
    have hpRay : (p:ℂ)∉realRay 0 := fun h=>(not_le_of_gt hp) (by simpa only [ofReal_re] using h.2)
    have hpSource : (p:ℂ)∈ball (0:ℂ) R\realRay 0 := ⟨by simpa only [mem_ball,dist_zero_right] using hpR,hpRay⟩
    have hzSource : z∈ball (0:ℂ) R\realRay 0 := ⟨by simpa only [mem_ball,dist_zero_right] using hzR,hzRay⟩
    have hsub : (ball (0:ℂ) R\realRay 0)⊆D.boundedDenjoyDomain R :=
      fun w hw=>⟨hw.1,fun hE=>hw.2 (D.complexFiniteBands_subset_realRay_zero hE)⟩
    have hsmall := rayGreen_sub_error_le_boundedGreen hp hepsilon.le
      (fun w hw=>(hA (hAR.trans_le hw).le).le) hpSource hzSource
    have hmono := perronGreen_mono (isOpen_ball.sdiff (isClosed_realRay 0))
      (isBounded_ball.subset diff_subset) (D.isOpen_boundedDenjoyDomain R)
      (D.isBounded_boundedDenjoyDomain R) hsub (D.boundedDenjoyDomain_barriers R)
      hpSource (subset_closure hzSource)
    have hlarge := D.boundedGreen_le_finiteDenjoyGreen hpΩ (hsub hpSource) (hsub hzSource) hzp
    linarith

#print axioms negative_mem_unboundedDenjoyDomain
#print axioms complexFiniteBands_subset_realRay_zero
#print axioms rayGreen_zero_le_finiteDenjoyGreen

end Cantor.InverseSpectral.Realization.FiniteGapData
