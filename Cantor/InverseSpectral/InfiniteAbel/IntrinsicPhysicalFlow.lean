module

public import Cantor.InverseSpectral.InfiniteAbel.FiniteIntrinsicHomeomorph

/-! # The genuine physical finite potential through the intrinsic Abel inverse

Source sheet reversal preserves every cosine gap node and the actual
trace. Target critical-gap orientation changes the physical frequency
vector to the single, consistent vector `-slitBase/pi`. Thus the literal
intrinsic harmonic-coordinate inverse represents exactly the already
constructed physical finite-gap potential, including its initial phase.
No identification of two different angle or character periods is used.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set
open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology BigOperators BoundedContinuousFunction

variable {N : ℕ} (D : FiniteGapData N)

def intrinsicDivisorTrace (theta : Divisors (Fin N)) : ℝ :=
  ∑j : Fin N,(D.left j+D.right j-2*gapNode (D.left j) (D.right j) (theta j))

theorem continuous_intrinsicDivisorTrace : Continuous D.intrinsicDivisorTrace := by
  unfold intrinsicDivisorTrace
  apply continuous_finsetSum
  intro j _
  exact continuous_const.sub ((continuous_gapNode (D.left j) (D.right j)).comp
    (continuous_apply j) |>.const_mul 2)

theorem intrinsicDivisorTrace_angles (t : Fin N → ℝ) :
    D.intrinsicDivisorTrace (fun j => (t j:Real.Angle)) = D.divisorTrace t := by
  simp only [intrinsicDivisorTrace,divisorTrace,gapNode,node,Real.Angle.cos_coe]

theorem intrinsicDivisorTrace_sign (theta : Divisors (Fin N)) :
    D.intrinsicDivisorTrace (D.intrinsicSign theta) = D.intrinsicDivisorTrace theta := by
  unfold intrinsicDivisorTrace
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : D.criticalGapSign j = 1 <;> simp [intrinsicSign,hj,gapNode]

theorem intrinsic_homeomorph_inverse_projection (q : Fin N → ℝ) :
    D.finiteIntrinsicAbelHomeomorph.symm (D.intrinsicSign (torusProjection q)) =
      D.intrinsicSign (fun j => (D.abelHomeomorph.symm (D.periodEquiv q) j:Real.Angle)) := by
  apply D.finiteIntrinsicAbelHomeomorph.injective
  rw [D.finiteIntrinsicAbelHomeomorph.apply_symm_apply]
  change D.intrinsicSign (torusProjection q) = D.intrinsicSign
    (D.finiteAbelTorusHomeomorph (divisorUnitHomeomorph
      (D.intrinsicSign (D.intrinsicSign
        (fun j => (D.abelHomeomorph.symm (D.periodEquiv q) j:Real.Angle))))))
  rw [D.intrinsicSign_involutive,divisorUnitHomeomorph_angles,
    D.finiteAbelTorusHomeomorph_projection]
  have heq : (2*Real.pi) • (fun j => D.abelHomeomorph.symm (D.periodEquiv q) j/(2*Real.pi)) =
      D.abelHomeomorph.symm (D.periodEquiv q) := by
    ext j
    simp only [Pi.smul_apply,smul_eq_mul]
    field_simp
  rw [heq,D.abelMap_inverse,D.periodEquiv.symm_apply_apply]

def intrinsicTraceObservable : C(FiniteTorus N,ℝ) :=
  ⟨fun t => D.intrinsicDivisorTrace (D.finiteIntrinsicAbelHomeomorph.symm t),
    D.continuous_intrinsicDivisorTrace.comp D.finiteIntrinsicAbelHomeomorph.symm.continuous⟩

theorem intrinsicTraceObservable_projection (q : Fin N → ℝ) :
    D.intrinsicTraceObservable (D.intrinsicSign (torusProjection q)) =
      D.traceObservable (torusProjection q) := by
  change D.intrinsicDivisorTrace
    (D.finiteIntrinsicAbelHomeomorph.symm (D.intrinsicSign (torusProjection q))) = _
  rw [D.intrinsic_homeomorph_inverse_projection,D.intrinsicDivisorTrace_sign,
    D.intrinsicDivisorTrace_angles,D.traceObservable_projection]

theorem intrinsicTraceObservable_eq_traceSign (t : FiniteTorus N) :
    D.intrinsicTraceObservable t = D.traceObservable (D.intrinsicSign t) := by
  obtain ⟨q,hq⟩ := (isOpenQuotientMap_torusProjection N).surjective (D.intrinsicSign t)
  have ht : D.intrinsicSign (torusProjection q) = t := by
    rw [hq,D.intrinsicSign_involutive]
  rw [← ht,D.intrinsicTraceObservable_projection,D.intrinsicSign_involutive]

theorem intrinsicSign_physicalSlitFlow (x : ℝ) :
    D.intrinsicSign (finiteTorusFlow (D.periodEquiv.symm (physicalDirection N)) x) =
      finiteTorusFlow (fun j => -D.finiteSlitBase j/Real.pi) x := by
  rw [D.periodEquiv_symm_physicalDirection]
  ext j
  rcases D.criticalGapSign_eq_one_or_neg_one j with hj | hj
  · simp [intrinsicSign,finiteTorusFlow,hj]
  · norm_num [intrinsicSign,finiteTorusFlow,hj,neg_div,neg_mul]

theorem intrinsicSign_negativeSlitFlow (x : ℝ) :
    D.intrinsicSign (finiteTorusFlow (fun j => -D.finiteSlitBase j/Real.pi) x) =
      finiteTorusFlow (D.periodEquiv.symm (physicalDirection N)) x := by
  have h := congrArg D.intrinsicSign (D.intrinsicSign_physicalSlitFlow x)
  simpa only [D.intrinsicSign_involutive] using h.symm

theorem finiteTracePotential_eq_intrinsicSlitFlow :
    D.finiteTracePotential (physicalDirection N) =
      compactFlowPotential (finiteTorusFlow (fun j => -D.finiteSlitBase j/Real.pi))
        (continuous_finiteTorusFlow _)
        (BoundedContinuousFunction.mkOfCompact D.intrinsicTraceObservable) := by
  ext x
  change D.traceObservable (finiteTorusFlow (D.periodEquiv.symm (physicalDirection N)) x) =
    D.intrinsicTraceObservable (finiteTorusFlow (fun j => -D.finiteSlitBase j/Real.pi) x)
  rw [D.intrinsicTraceObservable_eq_traceSign,D.intrinsicSign_negativeSlitFlow]

#print axioms continuous_intrinsicDivisorTrace
#print axioms intrinsicDivisorTrace_angles
#print axioms intrinsicDivisorTrace_sign
#print axioms intrinsic_homeomorph_inverse_projection
#print axioms intrinsicTraceObservable_projection
#print axioms intrinsicTraceObservable_eq_traceSign
#print axioms intrinsicSign_physicalSlitFlow
#print axioms intrinsicSign_negativeSlitFlow
#print axioms finiteTracePotential_eq_intrinsicSlitFlow

end Cantor.InverseSpectral.Realization.FiniteGapData
