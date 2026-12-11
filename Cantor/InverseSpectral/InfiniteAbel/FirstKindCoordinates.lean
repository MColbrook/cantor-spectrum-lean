module

public import Cantor.InverseSpectral.InfiniteAbel.FirstKindPeriods
public import Cantor.InverseSpectral.Realization.FiniteTracePotential

/-! # Actual inverse-period normalization of the first-kind boundary coordinates

The genuine inverse period map normalizes the actual gap increments to
Kronecker increments. The coordinates are continuous and vanish at zero.
Their full carrier step values and harmonic Denjoy extension are separate
consequences, not supplied or asserted by this normalization checkpoint.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter MeasureTheory Set TauCeti UpperHalfPlane Matrix
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

def firstKindImaginaryVector (x : ℝ) : Fin N→ℝ:=fun i=>(D.firstKindBoundary i.val x).im

def firstKindNormalizedBoundary (k : Fin N) (x : ℝ) : ℝ:=
  -2*D.criticalGapSign k*((D.periodEquiv.symm (D.firstKindImaginaryVector x)) k-
    (D.periodEquiv.symm (D.firstKindImaginaryVector 0)) k)

theorem firstKind_imaginary_gap_vector (j : Fin N) :
    D.firstKindImaginaryVector (D.right j)-D.firstKindImaginaryVector (D.left j)=
      D.periodEquiv (Pi.single j (-D.criticalGapSign j/2)) := by
  classical
  ext i
  rw [D.periodEquiv_apply]
  simp only [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change (D.firstKindBoundary i.val (D.right j)).im-(D.firstKindBoundary i.val (D.left j)).im=_
  rw [D.firstKind_gap_period]
  ring

theorem continuous_firstKindNormalizedBoundary (k : Fin N) :
    Continuous (D.firstKindNormalizedBoundary k) := by
  have hv : Continuous D.firstKindImaginaryVector:=continuous_pi (fun i=>
    Complex.continuous_im.comp (D.continuous_firstKindBoundary i.val))
  exact continuous_const.mul (((continuous_apply k).comp (D.periodEquiv.symm.continuous.comp hv)).sub continuous_const)

@[simp] theorem firstKindNormalizedBoundary_zero (k : Fin N) :
    D.firstKindNormalizedBoundary k 0=0 := by simp [firstKindNormalizedBoundary]

theorem firstKindNormalizedBoundary_gap_increment (k j : Fin N) :
    D.firstKindNormalizedBoundary k (D.right j)-D.firstKindNormalizedBoundary k (D.left j)=
      if k=j then (1:ℝ) else 0 := by
  classical
  have hvec : D.periodEquiv.symm (D.firstKindImaginaryVector (D.right j))-
      D.periodEquiv.symm (D.firstKindImaginaryVector (D.left j))=Pi.single j (-D.criticalGapSign j/2) := by
    rw [←map_sub,D.firstKind_imaginary_gap_vector,D.periodEquiv.symm_apply_apply]
  have hc:=congrFun hvec k
  by_cases hk : k=j
  · subst k
    simp only [Pi.sub_apply,Pi.single_eq_same] at hc
    rw [ite_eq_left rfl]
    dsimp only [firstKindNormalizedBoundary]
    linear_combination (-2*D.criticalGapSign j)*hc + D.criticalGapSign_sq j
  · simp only [Pi.sub_apply,Pi.single_eq_of_ne hk] at hc
    rw [ite_eq_right hk]
    dsimp only [firstKindNormalizedBoundary]
    linear_combination (-2*D.criticalGapSign k)*hc

#print axioms firstKind_imaginary_gap_vector
#print axioms continuous_firstKindNormalizedBoundary
#print axioms firstKindNormalizedBoundary_gap_increment

end Cantor.InverseSpectral.Realization.FiniteGapData
