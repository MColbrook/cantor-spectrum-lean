module

public import Cantor.InverseSpectral.InfiniteAbel.PartialPeriods

/-! # Exact first-kind contributions on both divisor semicircles

The genuine reflection symmetry of the moment density identifies the
second semicircle, including its integer winding. The literal harmonic
gap contribution therefore equals the normalized actual Abel integral
for every angle in a complete closed period.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter MeasureTheory Set TauCeti UpperHalfPlane Matrix
open Cantor.InverseSpectral.InfiniteAbel
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem firstKindMomentPrimitive_reflection_component (i j : Fin N) (theta : ℝ) :
    D.firstKindMomentPrimitive j (2*Real.pi-theta) i=
      D.periodMatrix i j-D.firstKindMomentPrimitive j theta i := by
  have hsym : (∫t in (0:ℝ)..theta,D.momentDensity i j t)=
      ∫t in (2*Real.pi-theta)..(2*Real.pi),D.momentDensity i j t := by
    have h := intervalIntegral.integral_comp_sub_left (D.momentDensity i j) (2*Real.pi)
      (a:=0) (b:=theta)
    simpa only [D.momentDensity_reflection,sub_zero] using h
  have hc := D.continuous_momentDensity i j
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:=volume) 0 (2*Real.pi-theta))
    (hc.intervalIntegrable (μ:=volume) (2*Real.pi-theta) (2*Real.pi))
  rw [←hsym,←D.periodMatrix_apply] at hsplit
  change (∫t in (0:ℝ)..(2*Real.pi-theta),D.momentDensity i j t)=
    D.periodMatrix i j-∫t in (0:ℝ)..theta,D.momentDensity i j t
  linarith

theorem firstKindMomentPrimitive_reflection (j : Fin N) (theta : ℝ) :
    D.firstKindMomentPrimitive j (2*Real.pi-theta)=
      D.periodEquiv (Pi.single j 1)-D.firstKindMomentPrimitive j theta := by
  classical
  ext i
  rw [D.periodEquiv_apply]
  simp only [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,mul_zero,mul_one,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Pi.sub_apply]
  exact D.firstKindMomentPrimitive_reflection_component i j theta

theorem normalizedGapPath_eq_periodIntegral (k j : Fin N) {theta : ℝ}
    (htheta : theta∈Icc 0 (2*Real.pi)) :
    normalizedGapPath (D.left j) (D.right j) (D.firstKindNormalizedBoundary k)
      (if k=j then 1 else 0) theta=
        D.criticalGapSign k*D.criticalGapSign j*
          (D.periodEquiv.symm (D.firstKindMomentPrimitive j theta)) k := by
  classical
  by_cases hhalf : theta≤Real.pi
  · exact D.normalizedGapPath_first_half k j ⟨htheta.1,hhalf⟩
  · let u : ℝ := 2*Real.pi-theta
    have hu : u∈Icc 0 Real.pi := by dsimp [u];constructor <;> linarith [htheta.2]
    have hnode : realGapNode (D.left j) (D.right j) theta=D.node j u := by
      simp [realGapNode,node,u,Real.cos_two_pi_sub]
    have hv : D.periodEquiv.symm (D.firstKindMomentPrimitive j u)=
        Pi.single j (1:ℝ)-D.periodEquiv.symm (D.firstKindMomentPrimitive j theta) := by
      rw [show u=2*Real.pi-theta from rfl,D.firstKindMomentPrimitive_reflection,map_sub,
        D.periodEquiv.symm_apply_apply]
    rw [normalizedGapPath,ite_eq_right hhalf,hnode,D.firstKindNormalized_partial_gap k j hu,hv]
    simp only [Pi.sub_apply]
    by_cases hk : k=j
    · subst k
      simp only [ite_true,Int.cast_one,Pi.single_eq_same]
      nlinarith [D.criticalGapSign_sq j]
    · simp only [ite_eq_right hk,Int.cast_zero,Pi.single_eq_of_ne hk]
      ring

theorem gapCircleContribution_eq_periodIntegral (k j : Fin N) {theta : ℝ}
    (htheta : theta∈Ico 0 (2*Real.pi)) :
    gapCircleContribution (D.left j) (D.right j) (D.firstKindNormalizedBoundary k)
      (if k=j then 1 else 0) (theta:Real.Angle)=
        ((D.criticalGapSign k*D.criticalGapSign j*
          (D.periodEquiv.symm (D.firstKindMomentPrimitive j theta)) k):AddCircle (1:ℝ)) := by
  rw [gapCircleContribution_coe htheta,D.normalizedGapPath_eq_periodIntegral k j (Ico_subset_Icc_self htheta)]

#print axioms firstKindMomentPrimitive_reflection_component
#print axioms firstKindMomentPrimitive_reflection
#print axioms normalizedGapPath_eq_periodIntegral
#print axioms gapCircleContribution_eq_periodIntegral

end Cantor.InverseSpectral.Realization.FiniteGapData
