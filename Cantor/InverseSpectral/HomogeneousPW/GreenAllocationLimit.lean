module

public import Cantor.InverseSpectral.HomogeneousPW.CriticalPerronBound
public import Cantor.InverseSpectral.HomogeneousPW.FiniteGreenBudget
public import Cantor.Operators.FiniteDenjoyGreenLimit

/-! # The genuine unbounded Green kernel is dominated by the actual allocation

Both sides are limits of their true bounded-domain counterparts on a
common cofinal sequence. No unbounded comparison, Green existence or
symmetry is added as an assumption.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set Metric Filter
open scoped Topology

theorem tendsto_add_natCast_atTop (R : ℝ) :
    Tendsto (fun n:ℕ=>R+(n:ℝ)) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro s
  obtain ⟨n₀,hn₀⟩:=exists_nat_gt (s-R)
  apply eventually_atTop.2
  refine ⟨n₀,?_⟩
  intro n hn
  have hn' : (n₀:ℝ)≤n:=Nat.cast_le.mpr hn
  linarith

end Cantor.InverseSpectral.HomogeneousPW

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology Filter
open Cantor.Operators Cantor.InverseSpectral.HomogeneousPW
open scoped Topology BigOperators ENNReal

variable {N : ℕ} (D : FiniteGapData N)

theorem tendsto_boundedDenjoyPerron_sample {R : ℝ} (hR : 0<R) {A : Set ℝ}
    (hAin : realBoundarySet A⊆ball (0:ℂ) R) {z : ℂ} (hz : z∈D.unboundedDenjoyDomain) :
    Tendsto (fun n:ℕ=>D.boundedDenjoyPerron (R+n) A z) atTop
      (𝓝 (D.exhaustedDenjoyPerron R A z)) := by
  apply (D.tendsto_clippedDenjoyPerron hR hAin z).congr'
  filter_upwards [(tendsto_add_natCast_atTop R).eventually_gt_atTop ‖z‖] with n hn
  exact if_pos (show z∈D.boundedDenjoyDomain (R+n) from ⟨by simpa only [mem_ball_zero_iff] using hn,hz⟩)

theorem criticalRoot_mem_unboundedDenjoy (j : Fin N) :
    (D.criticalRoot j:ℂ)∈D.unboundedDenjoyDomain := by
  intro h
  exact h.2.2 (mem_iUnion.mpr ⟨j,D.criticalRoot_mem j⟩)

end Cantor.InverseSpectral.Realization.FiniteGapData

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Real Complex TauCeti InnerProductSpace Metric Bornology Filter
open Cantor.Operators Cantor.InverseSpectral.Realization
open scoped Topology BigOperators ENNReal

theorem exists_universal_unbounded_green_allocation_constant :
    ∃a:ℝ,0<a ∧ ∀(N:ℕ)(D:FiniteGapData N)(kappa:ℝ),0<kappa→
      (∀x∈D.finiteBands,∀r:ℝ,0<r→ENNReal.ofReal (kappa*r)≤volume (D.finiteBands∩Ioo (x-r) (x+r)))→
      ∀R:ℝ,0<R→(∀j,realBoundarySet (D.criticalAllocatedBoundary kappa j)⊆ball (0:ℂ) R)→
      ∀j:Fin N,∀p:ℝ,(p:ℂ)∈D.unboundedDenjoyDomain→D.criticalRadius j/2<dist (p:ℂ) (D.criticalRoot j:ℂ)→
        D.finiteDenjoyGreen (D.criticalRoot j) (p:ℂ)≤
          ((1+|Real.log (80/kappa)|)/(a*kappa))*
            D.exhaustedDenjoyPerron R (D.criticalAllocatedBoundary kappa j) (p:ℂ) := by
  obtain ⟨a,ha,hbudget⟩:=exists_universal_finite_green_budget_constant
  refine ⟨a,ha,?_⟩
  intro N D kappa hkappa hden R hR hAin j p hp hout
  obtain ⟨R₀,hR₀,hcompare⟩:=hbudget N D kappa hkappa hden
  have hcp:=D.criticalRoot_mem_unboundedDenjoy j
  have hne : (p:ℂ)≠(D.criticalRoot j:ℂ) := by
    intro heq
    rw [heq,dist_self] at hout
    linarith [D.criticalRadius_pos j]
  have hGlim:=(D.tendsto_boundedDenjoyGreen_atTop hcp hp hne).comp (tendsto_add_natCast_atTop R)
  have hωlim:=D.tendsto_boundedDenjoyPerron_sample hR (hAin j) hp
  apply le_of_tendsto_of_tendsto hGlim (hωlim.const_mul ((1+|Real.log (80/kappa)|)/(a*kappa)))
  filter_upwards [(tendsto_add_natCast_atTop R).eventually_ge_atTop R₀,
    (tendsto_add_natCast_atTop R).eventually_gt_atTop ‖(p:ℂ)‖] with n hn hnball
  exact (hcompare (R+n) hn).1 j (p:ℂ) ⟨by simpa only [mem_ball_zero_iff] using hnball,hp⟩ hout

#print axioms exists_universal_unbounded_green_allocation_constant

end Cantor.InverseSpectral.HomogeneousPW
