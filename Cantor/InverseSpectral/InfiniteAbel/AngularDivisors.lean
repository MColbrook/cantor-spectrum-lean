module

public import Cantor.InverseSpectral.Realization.TraceSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Instances.AddCircle.Real

/-! # The actual infinite divisor torus and its continuous trace observable

Each gap is parametrized by its genuine angle circle, identifying the two
signs at each endpoint. Angle zero is the lower endpoint, consistently
with the checked finite physical Abel construction. Summability is proved
in the supremum-norm Banach space on the entire product torus.

This constructs divisor/trace data, not an infinite Jacobi inversion.
No Abel homeomorphism, character map, DCT or coordinate convergence is
assumed in these declarations.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Set Filter
open scoped Topology BigOperators BoundedContinuousFunction

instance compactSpaceAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨by positivity⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

abbrev Divisors (J : Type*) := J→Real.Angle

theorem angle_cos_bounds (theta : Real.Angle) : -1≤theta.cos ∧ theta.cos≤1 := by
  have h := Real.Angle.cos_sq_add_sin_sq theta
  constructor <;> nlinarith [sq_nonneg theta.sin,sq_nonneg (theta.cos+1),sq_nonneg (theta.cos-1)]

def gapNode (a b : ℝ) (theta : Real.Angle) : ℝ :=
  a+(b-a)*(1-theta.cos)/2

theorem gapNode_mem_Icc {a b : ℝ} (hab : a≤b) (theta : Real.Angle) : gapNode a b theta∈Icc a b := by
  have h := angle_cos_bounds theta
  dsimp only [gapNode]
  constructor <;> nlinarith

@[simp] theorem gapNode_zero (a b : ℝ) : gapNode a b 0=a := by simp [gapNode]

theorem continuous_gapNode (a b : ℝ) : Continuous (gapNode a b) :=
  continuous_const.add ((continuous_const.mul (continuous_const.sub Real.Angle.continuous_cos)).div_const 2)

theorem gapNode_trace (a b : ℝ) (theta : Real.Angle) :
    a+b-2*gapNode a b theta=(b-a)*theta.cos := by dsimp [gapNode];ring

def traceTerm {J : Type*} (a b : J→ℝ) (j : J) : Divisors J→ᵇℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun theta=>(b j-a j)*(theta j).cos,
      continuous_const.mul (Real.Angle.continuous_cos.comp (continuous_apply j))⟩

@[simp] theorem traceTerm_apply {J : Type*} (a b : J→ℝ) (j : J) (theta : Divisors J) :
    traceTerm a b j theta=a j+b j-2*gapNode (a j) (b j) (theta j) := by
  exact (gapNode_trace _ _ _).symm

theorem norm_traceTerm_le {J : Type*} (a b : J→ℝ) (hab : ∀j,a j≤b j) (j : J) :
    ‖traceTerm a b j‖≤b j-a j := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro theta
  rw [traceTerm_apply,Real.norm_eq_abs,gapNode_trace]
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hab j))]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (hab j)) (abs_le.mpr (angle_cos_bounds _))

theorem summable_traceTerm {J : Type*} (a b : J→ℝ) (hab : ∀j,a j≤b j)
    (hs : Summable (fun j=>b j-a j)) : Summable (traceTerm a b) :=
  hs.of_norm_bounded (norm_traceTerm_le a b hab)

def traceObservable {J : Type*} (a b : J→ℝ) : Divisors J→ᵇℝ := ∑'j,traceTerm a b j

theorem traceObservable_apply {J : Type*} (a b : J→ℝ) (hab : ∀j,a j≤b j)
    (hs : Summable (fun j=>b j-a j)) (theta : Divisors J) :
    traceObservable a b theta=∑'j,(a j+b j-2*gapNode (a j) (b j) (theta j)) := by
  calc
    _ = ∑'j,traceTerm a b j theta :=
      (BoundedContinuousFunction.evalCLM ℝ theta).map_tsum (summable_traceTerm a b hab hs)
    _ = _ := tsum_congr (fun j=>traceTerm_apply a b j theta)

theorem norm_traceObservable_le {J : Type*} (a b : J→ℝ) (hab : ∀j,a j≤b j)
    (hs : Summable (fun j=>b j-a j)) : ‖traceObservable a b‖≤∑'j,(b j-a j) :=
  tsum_of_norm_bounded hs.hasSum (norm_traceTerm_le a b hab)

theorem traceObservable_uniform_tail (a b : ℕ→ℝ) (hab : ∀j,a j≤b j)
    (hs : Summable (fun j=>b j-a j)) (n : ℕ) :
    ‖traceObservable a b-∑j∈Finset.range n,traceTerm a b j‖≤∑'j,(b (j+n)-a (j+n)) := by
  have ht := summable_traceTerm a b hab hs
  have heq : traceObservable a b-∑j∈Finset.range n,traceTerm a b j=∑'j,traceTerm a b (j+n) := by
    rw [sub_eq_iff_eq_add]
    exact (ht.sum_add_tsum_nat_add n).symm.trans (add_comm _ _)
  rw [heq]
  exact tsum_of_norm_bounded ((summable_nat_add_iff n).mpr hs).hasSum
    (fun j=>norm_traceTerm_le a b hab (j+n))

#print axioms angle_cos_bounds
#print axioms gapNode_mem_Icc
#print axioms gapNode_zero
#print axioms continuous_gapNode
#print axioms gapNode_trace
#print axioms traceTerm_apply
#print axioms norm_traceTerm_le
#print axioms summable_traceTerm
#print axioms traceObservable_apply
#print axioms norm_traceObservable_le
#print axioms traceObservable_uniform_tail

end Cantor.InverseSpectral.InfiniteAbel
