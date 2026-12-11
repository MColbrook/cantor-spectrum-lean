module

public import Cantor.InverseSpectral.InfiniteAbel.GapArc
public import Cantor.InverseSpectral.InfiniteAbel.BoundedCoordinates

/-! # Actual two-sheet Abel contributions, including the diagonal circle

An integer boundary increment is closed only after passage to the
ordinary character circle `AddCircle 1`. A continuous real path on the
two semicircles is constructed explicitly; its endpoints differ by the
proved integer increment. The finite intrinsic Abel map is the literal
sum of these contributions for the genuine normalized harmonic functions.
No identification with the infinite Abel inverse is asserted here.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Set
open scoped Topology BigOperators

def normalizedGapPath (a b : ℝ) (omega : ℝ→ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  if t≤Real.pi then (omega (realGapNode a b t)-omega a)/2
  else (n:ℝ)-(omega (realGapNode a b t)-omega a)/2

theorem continuous_normalizedGapPath {a b : ℝ} {omega : ℝ→ℝ} {n : ℤ}
    (hc : Continuous omega) (hjump : omega b-omega a=(n:ℝ)) :
    Continuous (normalizedGapPath a b omega n) := by
  apply continuous_if ?_
    (((hc.comp (continuous_realGapNode a b)).sub continuous_const).div_const 2).continuousOn
    (continuous_const.sub (((hc.comp (continuous_realGapNode a b)).sub continuous_const).div_const 2)).continuousOn
  intro t ht
  have htpi : t=Real.pi := by simpa only [show {t : ℝ|t≤Real.pi}=Iic Real.pi from rfl,
    frontier_Iic,mem_singleton_iff] using ht
  rw [htpi]
  change (omega (realGapNode a b Real.pi)-omega a)/2=
    (n:ℝ)-(omega (realGapNode a b Real.pi)-omega a)/2
  rw [realGapNode_pi,hjump]
  ring

def gapCircleContribution (a b : ℝ) (omega : ℝ→ℝ) (n : ℤ) : Real.Angle→AddCircle (1:ℝ) :=
  letI : Fact (0<2*Real.pi) := ⟨by positivity⟩
  AddCircle.liftIco (2*Real.pi) 0 (fun t=>(normalizedGapPath a b omega n t:AddCircle (1:ℝ)))

theorem continuous_gapCircleContribution {a b : ℝ} {omega : ℝ→ℝ} {n : ℤ}
    (hc : Continuous omega) (hjump : omega b-omega a=(n:ℝ)) :
    Continuous (gapCircleContribution a b omega n) := by
  letI : Fact (0<2*Real.pi) := ⟨by positivity⟩
  apply AddCircle.liftIco_zero_continuous ?_
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_normalizedGapPath hc hjump)).continuousOn
  simp [normalizedGapPath,Real.pi_pos.le,
    show ¬2*Real.pi≤Real.pi by linarith [Real.pi_pos]]
  apply Eq.symm
  exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨n,by simp⟩

theorem gapCircleContribution_coe {a b t : ℝ} {omega : ℝ→ℝ} {n : ℤ}
    (ht : t∈Ico 0 (2*Real.pi)) :
    gapCircleContribution a b omega n (t:Real.Angle)=
      (normalizedGapPath a b omega n t:AddCircle (1:ℝ)) := by
  letI : Fact (0<2*Real.pi) := ⟨by positivity⟩
  exact AddCircle.liftIco_zero_coe_apply ht

@[simp] theorem gapCircleContribution_zero (a b : ℝ) (omega : ℝ→ℝ) (n : ℤ) :
    gapCircleContribution a b omega n 0=0 := by
  rw [←Real.Angle.coe_zero,gapCircleContribution_coe (show (0:ℝ)∈Ico 0 (2*Real.pi) by
    exact ⟨le_rfl,by positivity⟩)]
  simp [normalizedGapPath,Real.pi_pos.le]

#print axioms continuous_normalizedGapPath
#print axioms continuous_gapCircleContribution
#print axioms gapCircleContribution_coe
#print axioms gapCircleContribution_zero

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology BigOperators

variable {N : ℕ} (D : FiniteGapData N)

def finiteIntrinsicAbelMap (theta : Divisors (Fin N)) : Fin N→AddCircle (1:ℝ) :=
  fun k=>∑j : Fin N,gapCircleContribution (D.left j) (D.right j)
    (D.firstKindNormalizedBoundary k) (if k=j then 1 else 0) (theta j)

theorem continuous_finiteIntrinsicAbelMap : Continuous D.finiteIntrinsicAbelMap := by
  classical
  apply continuous_pi
  intro k
  apply continuous_finsetSum
  intro j _
  apply (continuous_gapCircleContribution (D.continuous_firstKindNormalizedBoundary k) ?_).comp
    (continuous_apply j)
  simpa only [Int.cast_ite,Int.cast_one,Int.cast_zero] using
    D.firstKindNormalizedBoundary_gap_increment k j

@[simp] theorem finiteIntrinsicAbelMap_zero : D.finiteIntrinsicAbelMap 0=0 := by
  ext k
  simp [finiteIntrinsicAbelMap]

#print axioms continuous_finiteIntrinsicAbelMap
#print axioms finiteIntrinsicAbelMap_zero

end Cantor.InverseSpectral.Realization.FiniteGapData
