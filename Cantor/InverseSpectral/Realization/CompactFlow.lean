module

public import Cantor.AlmostPeriodic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Continuous observables of compact linear flows

This is the compact-torus step in the corrected almost-periodicity argument
of Gesztesy--Yuditskii (2006), Theorem 2.5. It proves a genuine strict supremum
norm Bohr almost-periodicity statement. No density or rational independence of
the frequencies is required: a finite net is chosen in the actual orbit.

The proof reuses Mathlib's compactness-to-total-boundedness theorem, finite
approximation with centres in the given set, and the Heine--Cantor theorem.
It does not assert the inverse-spectral/Abel-map construction of the flow.
-/

@[expose] public section

namespace Cantor.InverseSpectral.Realization

open Set Filter
open scoped Topology BigOperators BoundedContinuousFunction

variable {G : Type*} [NormedAddCommGroup G] [CompactSpace G]

/-- The actual bounded continuous function obtained by observing a compact
additive flow. The homomorphism is not required to have dense image. -/
noncomputable def compactFlowPotential (A : ℝ →+ G) (hA : Continuous A)
    (F : G →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  F.compContinuous ⟨A, hA⟩

omit [CompactSpace G] in
@[simp] theorem compactFlowPotential_apply (A : ℝ →+ G) (hA : Continuous A)
    (F : G →ᵇ ℝ) (x : ℝ) : compactFlowPotential A hA F x = F (A x) := rfl

/-- A compact-group linear flow gives the standard strict uniform Bohr
almost-periodicity condition. This includes every finite-dimensional torus
flow, with arbitrary real frequencies. -/
theorem bohrAlmostPeriodic_compactFlow (A : ℝ →+ G) (hA : Continuous A)
    (F : G →ᵇ ℝ) : BohrAlmostPeriodic (compactFlowPotential A hA F) := by
  classical
  intro delta hdelta
  have huc : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous F.continuous
  obtain ⟨epsilon, hepsilon, hcontrol⟩ :=
    Metric.uniformContinuous_iff.mp huc (delta/2) (by linarith)
  have htotal : TotallyBounded (range A) :=
    isCompact_univ.totallyBounded.subset (subset_univ _)
  obtain ⟨s, hs, hsfin, hnet⟩ := Metric.finite_approx_of_totallyBounded htotal
    epsilon hepsilon
  let : Fintype s := hsfin.fintype
  choose time htime using fun y : s => hs y.property
  let R : ℝ := 1 + ∑ y : s, |time y|
  have hR : 0 < R := by
    have hsum : 0 ≤ ∑ y : s, |time y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [R]
    linarith
  refine ⟨R, hR, ?_⟩
  intro x
  obtain ⟨y, hy, hnear⟩ := mem_iUnion₂.mp (hnet (mem_range_self x))
  let z : s := ⟨y,hy⟩
  let tau : ℝ := x-time z
  have htimebound : |time z| ≤ ∑ y : s, |time y| :=
    Finset.single_le_sum (f := fun y : s => |time y|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ z)
  have hdist : dist tau x ≤ R := by
    have heq : tau-x = -(time z) := by dsimp [tau]; ring
    rw [Real.dist_eq, heq, abs_neg]
    dsimp [R]
    linarith
  have hsmall : ‖A tau‖ < epsilon := by
    have hnear' : dist (A x) (A (time z)) < epsilon := by
      rw [htime z]
      exact Metric.mem_ball.mp hnear
    simpa only [dist_eq_norm, tau, map_sub] using hnear'
  refine ⟨tau, hdist, lt_of_le_of_lt ?_ (by linarith : delta/2 < delta)⟩
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro t
  have hphase : dist (A (t+tau)) (A t) < epsilon := by
    simpa only [map_add, dist_eq_norm, add_sub_cancel_left] using hsmall
  have hvalue := hcontrol hphase
  exact (show ‖F (A (t+tau))-F (A t)‖ < delta/2 by
    simpa only [dist_eq_norm] using hvalue).le

#print axioms compactFlowPotential_apply
#print axioms bohrAlmostPeriodic_compactFlow

end Cantor.InverseSpectral.Realization
