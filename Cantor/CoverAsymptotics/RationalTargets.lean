module

public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Rational target intervals

This is the enumeration and density step in Theorem 3.1 of the supplied
Cantor-spectrum manuscript. Every bounded nonempty rational-endpoint interval
occurs. The selected target in that interval is arbitrary, so the construction
can avoid the null set of forbidden endpoint translates at each stage.

The enumeration reuses Mathlib's `Encodable.ofCountable` and
`Encodable.surjective_decode_getD`; density reuses the Archimedean rational
density theorem and the metric neighborhood characterization of DenseRange.
All are from canonical Mathlib56a005855ea17e0b0958f73ec801ae140b0a1679,
Apache-2.0. No target is fixed to a midpoint.
-/

@[expose] public section

namespace Cantor

open Set
open scoped Topology

/-- A nonempty bounded open interval specified by its rational endpoints. -/
abbrev RationalTargetInterval := {p : ℚ × ℚ // p.1 < p.2}

/-- A harmless fallback used only at codes not decoding to an interval. -/
def defaultRationalTargetInterval : RationalTargetInterval :=
  ⟨(0,1), by norm_num⟩

/-- A surjective natural enumeration of all valid rational-endpoint intervals.
Repetition at invalid codes has no mathematical effect. -/
noncomputable def rationalTargetInterval (n : ℕ) : RationalTargetInterval := by
  letI : Encodable RationalTargetInterval := Encodable.ofCountable _
  exact (Encodable.decode n).getD defaultRationalTargetInterval

theorem rationalTargetInterval_surjective : Function.Surjective rationalTargetInterval := by
  letI : Encodable RationalTargetInterval := Encodable.ofCountable _
  exact Encodable.surjective_decode_getD RationalTargetInterval defaultRationalTargetInterval

noncomputable def rationalTargetLeft (n : ℕ) : ℝ :=
  ((rationalTargetInterval n).val.1 : ℝ)

noncomputable def rationalTargetRight (n : ℕ) : ℝ :=
  ((rationalTargetInterval n).val.2 : ℝ)

theorem rationalTargetLeft_lt_right (n : ℕ) :
    rationalTargetLeft n < rationalTargetRight n := by
  have h := (rationalTargetInterval n).property
  unfold rationalTargetLeft rationalTargetRight
  exact_mod_cast h

theorem rationalTargetInterval_nonempty (n : ℕ) :
    (Ioo (rationalTargetLeft n) (rationalTargetRight n)).Nonempty :=
  nonempty_Ioo.mpr (rationalTargetLeft_lt_right n)

/-- Every prescribed rational-endpoint interval occurs in the enumeration. -/
theorem exists_rationalTargetInterval (a b : ℚ) (hab : a < b) :
    ∃ n, rationalTargetLeft n = (a:ℝ) ∧ rationalTargetRight n = (b:ℝ) := by
  obtain ⟨n, hn⟩ := rationalTargetInterval_surjective ⟨(a,b),hab⟩
  refine ⟨n, ?_, ?_⟩ <;>
    simp only [rationalTargetLeft, rationalTargetRight, hn]

/-- Any choice of one point in each enumerated interval is dense. This allows
the chosen points to avoid the stage-dependent forbidden null sets. -/
theorem denseRange_of_rational_targets {t : ℕ → ℝ}
    (ht : ∀ n, t n ∈ Ioo (rationalTargetLeft n) (rationalTargetRight n)) :
    DenseRange t := by
  rw [Metric.denseRange_iff]
  intro x r hr
  obtain ⟨a, haxr, hax⟩ := exists_rat_btwn (by linarith : x-r < x)
  obtain ⟨b, hbx, hbxr⟩ := exists_rat_btwn (by linarith : x < x+r)
  have hab : a < b := by exact_mod_cast hax.trans hbx
  obtain ⟨n, ha, hb⟩ := exists_rationalTargetInterval a b hab
  have htn := ht n
  rw [ha, hb] at htn
  refine ⟨n, ?_⟩
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [htn.1, htn.2], by linarith [htn.1, htn.2]⟩

/-- A closed set omitting those arbitrary rational-interval targets is nowhere
dense. Closedness is essential: empty interior alone would not suffice. -/
theorem nowhereDense_of_omitted_rational_targets {E : Set ℝ}
    (hE : IsClosed E) {t : ℕ → ℝ}
    (ht : ∀ n, t n ∈ Ioo (rationalTargetLeft n) (rationalTargetRight n))
    (homit : ∀ n, t n ∉ E) : IsNowhereDense E := by
  rw [IsNowhereDense, hE.closure_eq]
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨y, hyInterior, hyRange⟩ :=
    (denseRange_of_rational_targets ht).inter_open_nonempty
      (interior E) isOpen_interior ⟨x,hx⟩
  obtain ⟨n, rfl⟩ := hyRange
  exact homit n (interior_subset hyInterior)

#print axioms rationalTargetInterval_surjective
#print axioms rationalTargetLeft_lt_right
#print axioms rationalTargetInterval_nonempty
#print axioms exists_rationalTargetInterval
#print axioms denseRange_of_rational_targets
#print axioms nowhereDense_of_omitted_rational_targets

end Cantor
