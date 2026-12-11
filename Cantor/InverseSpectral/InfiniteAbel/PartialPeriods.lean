module

public import Cantor.InverseSpectral.InfiniteAbel.GapCircleContribution

/-! # Exact partial first-kind periods and intrinsic Abel contributions

The angular FTC identifies every partial gap integral, not only its full
period. Applying the actual inverse period map identifies the literal
harmonic-coordinate contribution with the finite Abel integral, retaining
both sheet signs and the factor one half.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter MeasureTheory Set TauCeti UpperHalfPlane
open Cantor.InverseSpectral.InfiniteAbel
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

def firstKindMomentPrimitive (j : Fin N) (theta : ℝ) : Fin N→ℝ :=
  fun i=>∫t in (0:ℝ)..theta,D.momentDensity i j t

theorem firstKind_partial_gap_period (i j : Fin N) {theta : ℝ}
    (htheta : theta∈Icc 0 Real.pi) :
    (D.firstKindBoundary i.val (D.node j theta)).im-(D.firstKindBoundary i.val (D.left j)).im=
      -D.criticalGapSign j*(D.firstKindMomentPrimitive j theta i) := by
  have hc : Continuous (fun t : ℝ=>(D.firstKindBoundary i.val (D.node j t)).im) :=
    Complex.continuous_im.comp ((D.continuous_firstKindBoundary i.val).comp (D.continuous_node j))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htheta.1 hc.continuousOn
    (fun t ht=>D.hasDerivAt_firstKindBoundary_node_im i j ⟨ht.1,ht.2.trans_le htheta.2⟩)
    ((continuous_const.mul (D.continuous_momentDensity i j)).intervalIntegrable 0 theta)
  rw [D.node_zero,intervalIntegral.integral_const_mul] at hftc
  exact hftc.symm

theorem firstKind_partial_gap_vector (j : Fin N) {theta : ℝ}
    (htheta : theta∈Icc 0 Real.pi) :
    D.firstKindImaginaryVector (D.node j theta)-D.firstKindImaginaryVector (D.left j)=
      -D.criticalGapSign j • D.firstKindMomentPrimitive j theta := by
  ext i
  exact D.firstKind_partial_gap_period i j htheta

theorem firstKindNormalized_partial_gap (k j : Fin N) {theta : ℝ}
    (htheta : theta∈Icc 0 Real.pi) :
    D.firstKindNormalizedBoundary k (D.node j theta)-D.firstKindNormalizedBoundary k (D.left j)=
      2*D.criticalGapSign k*D.criticalGapSign j*
        (D.periodEquiv.symm (D.firstKindMomentPrimitive j theta)) k := by
  have hv : D.periodEquiv.symm (D.firstKindImaginaryVector (D.node j theta))-
      D.periodEquiv.symm (D.firstKindImaginaryVector (D.left j))=
        -D.criticalGapSign j • D.periodEquiv.symm (D.firstKindMomentPrimitive j theta) := by
    rw [←map_sub,D.firstKind_partial_gap_vector j htheta,map_smul]
  have hk := congrFun hv k
  dsimp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hk
  dsimp only [firstKindNormalizedBoundary]
  linear_combination (-2*D.criticalGapSign k)*hk

theorem normalizedGapPath_first_half (k j : Fin N) {theta : ℝ}
    (htheta : theta∈Icc 0 Real.pi) :
    normalizedGapPath (D.left j) (D.right j) (D.firstKindNormalizedBoundary k)
      (if k=j then 1 else 0) theta=
        D.criticalGapSign k*D.criticalGapSign j*
          (D.periodEquiv.symm (D.firstKindMomentPrimitive j theta)) k := by
  rw [normalizedGapPath,ite_eq_left htheta.2]
  change (D.firstKindNormalizedBoundary k (D.node j theta)-D.firstKindNormalizedBoundary k (D.left j))/2=_
  rw [D.firstKindNormalized_partial_gap k j htheta]
  ring

#print axioms firstKind_partial_gap_period
#print axioms firstKind_partial_gap_vector
#print axioms firstKindNormalized_partial_gap
#print axioms normalizedGapPath_first_half

end Cantor.InverseSpectral.Realization.FiniteGapData
