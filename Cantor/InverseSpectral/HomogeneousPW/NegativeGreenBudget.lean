module

public import Cantor.InverseSpectral.HomogeneousPW.GreenAllocationLimit

/-! # The uniform correctly scaled actual Green budget at negative energy

The actual Green kernel and harmonic allocations are compared on their
common exhaustion. Squared pullback supplies the genuine factor `1/y`.
This estimate is uniform over finite selections with fixed homogeneity
and total gap budget. Identification of the normalized Martin limit is
a separate theorem.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology Filter
open Cantor.Operators Cantor.InverseSpectral.HomogeneousPW
open scoped Topology BigOperators ENNReal

variable {N : ℕ} (D : FiniteGapData N)

theorem negative_square_mem_unboundedDenjoy {y : ℝ} (hy : 0<y) :
    (-(y^2:ℝ):ℂ)∈D.unboundedDenjoyDomain := by
  intro h
  have hh : 0≤-(y^2):=h.2.1
  nlinarith

theorem negative_square_outside_critical_half_ball (j : Fin N) {y : ℝ} (hy : 0<y) :
    D.criticalRadius j/2<dist (-(y^2:ℝ):ℂ) (D.criticalRoot j:ℂ) := by
  have hc : 0<D.criticalRoot j:=(D.left_pos j).trans (D.criticalRoot_mem j).1
  have hd : D.criticalRadius j≤D.criticalRoot j-D.left j:=min_le_left _ _
  rw [dist_eq_norm,←Complex.ofReal_neg,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_neg (by nlinarith : -(y^2)-D.criticalRoot j<0)]
  linarith [D.criticalRadius_pos j,D.left_pos j,sq_nonneg y]

end Cantor.InverseSpectral.Realization.FiniteGapData

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Real Complex TauCeti InnerProductSpace Metric Bornology Filter
open Cantor.Operators Cantor.InverseSpectral.Realization
open scoped Topology BigOperators ENNReal

theorem exists_universal_negative_green_budget_constant :
    ∃a:ℝ,0<a ∧ ∀(N:ℕ)(D:FiniteGapData N)(kappa:ℝ),0<kappa→
      (∀x∈D.finiteBands,∀r:ℝ,0<r→ENNReal.ofReal (kappa*r)≤volume (D.finiteBands∩Ioo (x-r) (x+r)))→
      ∀G:ℝ,(∑j:Fin N,(D.right j-D.left j))≤G→
      ∀y:ℝ,0<y→y*(∑j:Fin N,D.finiteDenjoyGreen (-(y^2)) (D.criticalRoot j:ℂ))≤
        ((1+|Real.log (80/kappa)|)/(a*kappa))*
          ((4*(40/kappa)+(40/kappa+2)*G)/Real.pi) := by
  obtain ⟨a,ha,hcompare⟩:=exists_universal_unbounded_green_allocation_constant
  refine ⟨a,ha,?_⟩
  intro N D kappa hkappa hden G hG y hy
  obtain ⟨R,hR,hAin,hallocation⟩:=D.exists_critical_perron_negative_axis_bound hkappa hden hG
  let C : ℝ:=(1+|Real.log (80/kappa)|)/(a*kappa)
  have hC : 0≤C:=by dsimp [C];positivity
  have hp : ((-(y^2):ℝ):ℂ)∈D.unboundedDenjoyDomain := by
    simpa only [Complex.ofReal_neg] using D.negative_square_mem_unboundedDenjoy hy
  have hterm (j:Fin N) : D.finiteDenjoyGreen (-(y^2)) (D.criticalRoot j:ℂ)≤
      C*D.exhaustedDenjoyPerron R (D.criticalAllocatedBoundary kappa j) (-(y^2:ℝ):ℂ) := by
    rw [D.finiteDenjoyGreen_symm hp (D.criticalRoot_mem_unboundedDenjoy j)]
    simpa only [Complex.ofReal_neg] using hcompare N D kappa hkappa hden R hR hAin j (-(y^2)) hp
      (by simpa only [Complex.ofReal_neg] using D.negative_square_outside_critical_half_ball j hy)
  calc
    _≤y*(∑j:Fin N,C*D.exhaustedDenjoyPerron R (D.criticalAllocatedBoundary kappa j) (-(y^2:ℝ):ℂ)):=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _=>hterm j)) hy.le
    _=C*(y*(∑j:Fin N,D.exhaustedDenjoyPerron R (D.criticalAllocatedBoundary kappa j) (-(y^2:ℝ):ℂ))):=by
      rw [←Finset.mul_sum];ring
    _≤_:=mul_le_mul_of_nonneg_left (hallocation y hy) hC

#print axioms exists_universal_negative_green_budget_constant

end Cantor.InverseSpectral.HomogeneousPW
