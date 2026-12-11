module

public import Cantor.InverseSpectral.HomogeneousPW.NegativeGreenBudget
public import Cantor.InverseSpectral.HomogeneousPW.MartinHeightValue
public import Cantor.Operators.FiniteDenjoyMartinLimit

/-! # The uniform unweighted budget for actual finite spectral slit heights

The actual correctly normalized Martin limit is applied to the genuine
negative-axis Green budget. The values of the genuine finite spectral
Martin function at its critical points are its actual slit heights.
Thus only the source homogeneity and total gap budget remain as inputs.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Real Complex TauCeti InnerProductSpace Metric Bornology Filter
open Cantor.Operators Cantor.InverseSpectral.Realization
open scoped Topology BigOperators ENNReal

theorem exists_universal_finite_slit_height_budget_constant :
    ∃a:ℝ,0<a ∧ ∀(N:ℕ)(D:FiniteGapData N)(kappa:ℝ),0<kappa→
      (∀x∈D.finiteBands,∀r:ℝ,0<r→ENNReal.ofReal (kappa*r)≤volume (D.finiteBands∩Ioo (x-r) (x+r)))→
      ∀G:ℝ,(∑j:Fin N,(D.right j-D.left j))≤G→
        (∑j:Fin N,D.finiteSlitHeight j)≤
          (((1+|Real.log (80/kappa)|)/(a*kappa))*
            ((4*(40/kappa)+(40/kappa+2)*G)/Real.pi))/2 := by
  obtain ⟨a,ha,hgreen⟩:=exists_universal_negative_green_budget_constant
  refine ⟨a,ha,?_⟩
  intro N D kappa hkappa hden G hG
  have hlim : Tendsto (fun y:ℝ=>∑j:Fin N,(y/2)*D.finiteDenjoyGreen (-(y^2)) (D.criticalRoot j:ℂ))
      atTop (𝓝 (∑j:Fin N,D.finiteSlitHeight j)) := by
    apply tendsto_finsetSum
    intro j _
    simpa only [D.actual_finiteMartin_criticalRoot_eq_slitHeight] using
      D.tendsto_scaled_finiteDenjoyGreen (D.criticalRoot j:ℂ)
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  rw [←Finset.mul_sum]
  have hh:=hgreen N D kappa hkappa hden G hG y hy
  nlinarith

theorem exists_uniform_finite_height_bound {kappa : ℝ} (hkappa : 0<kappa) (G : ℝ) :
    ∃K:ℝ,0<K ∧ ∀(N:ℕ)(D:FiniteGapData N),
      (∀x∈D.finiteBands,∀r:ℝ,0<r→ENNReal.ofReal (kappa*r)≤volume (D.finiteBands∩Ioo (x-r) (x+r)))→
      (∑j:Fin N,(D.right j-D.left j))≤G→(∑j:Fin N,D.finiteSlitHeight j)≤K := by
  obtain ⟨a,ha,hbound⟩:=exists_universal_finite_slit_height_budget_constant
  let B : ℝ:=(((1+|Real.log (80/kappa)|)/(a*kappa))*
    ((4*(40/kappa)+(40/kappa+2)*G)/Real.pi))/2
  refine ⟨max B 0+1,by positivity,?_⟩
  intro N D hden hG
  exact (hbound N D kappa hkappa hden G hG).trans
    ((le_max_left B 0).trans (by linarith))

#print axioms exists_universal_finite_slit_height_budget_constant
#print axioms exists_uniform_finite_height_bound

end Cantor.InverseSpectral.HomogeneousPW
