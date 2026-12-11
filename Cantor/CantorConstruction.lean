module

public import Cantor.GapConstruction
public import Cantor.GapMeasureBudget
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# The homogeneous Cantor construction with nowhere dense sum

This file proves Theorem 3.1 of the supplied paper in its full stated scope.
The only hypotheses are its nonempty compact set, interval covers with the
specified logarithmic rate, and 0<gamma<1. All stage and gap existence,
separation, strict measure bounds, homogeneity and topology are proved in the
imported construction, not supplied as assumptions.
-/

@[expose] public section

namespace Cantor

open Set MeasureTheory Filter
open scoped Topology Pointwise

/-- A set is nowhere dense if a translate of it lies in a nowhere dense set. -/
theorem nowhereDense_of_translate_subset {B E : Set ℝ} (hE : IsNowhereDense E)
    (d : ℝ) (hsub : ∀ b ∈ B, d+b ∈ E) : IsNowhereDense B := by
  have himage : IsNowhereDense ((fun b : ℝ => d+b) '' B) := by
    apply hE.mono
    rintro y ⟨b, hb, rfl⟩
    exact hsub b hb
  have hback := (Homeomorph.addLeft (-d)).isInducing.isNowhereDense_image himage
  have heq : (fun y : ℝ => -d+y) '' ((fun b : ℝ => d+b) '' B) = B := by
    ext x
    constructor
    · rintro ⟨y, ⟨b, hb, rfl⟩, rfl⟩
      simpa using hb
    · intro hx
      exact ⟨d+x, ⟨x, hx, rfl⟩, by ring⟩
  change IsNowhereDense ((fun y : ℝ => -d+y) '' ((fun b : ℝ => d+b) '' B)) at hback
  rwa [heq] at hback

/-- **Theorem 3.1 of the supplied manuscript.** For every nonempty compact D
with the paper's interval-covering rate and every 0<gamma<1, there is an actual
compact homogeneous Cantor B inside [0,1], containing both endpoints, with
Lebesgue measure greater than 1-gamma and D+B nowhere dense. The exact 7/16
local density is retained, and nonempty/perfect/nowhere-dense are all explicit. -/
theorem homogeneous_cantor_nowhere_dense_sum {D : Set ℝ} {M : ℕ → ℕ} {rho : ℕ → ℝ}
    (hDcompact : IsCompact D) (hDnonempty : D.Nonempty)
    (hcovers : IntervalCovers D M rho) (hM : ∀ j, 1 ≤ M j)
    (hrho : ∀ j, rho j ∈ Ioo (0:ℝ) 1)
    (hratio : Tendsto (fun j => Real.log (1/rho j) /
      (Real.log ((M j:ℝ)+1))^2) atTop atTop)
    {gamma : ℝ} (hgamma : 0<gamma) (hgamma1 : gamma<1) :
    ∃ B : Set ℝ, IsCompact B ∧ B ⊆ Icc 0 1 ∧ 0 ∈ B ∧ 1 ∈ B ∧
      ENNReal.ofReal (1-gamma) < volume B ∧ IsNowhereDense (D+B) ∧
      (∀ x ∈ B, ∀ r : ℝ, 0<r → r≤1 →
        ENNReal.ofReal ((7/16:ℝ)*r) ≤ volume (B ∩ Ioo (x-r) (x+r))) ∧
      B.Nonempty ∧ Perfect B ∧ IsNowhereDense B := by
  obtain ⟨S,t,m,hm,hcard,htau,hlen,htarget,homit⟩ :=
    exists_separated_gap_construction hDcompact hDnonempty hcovers hM
      (fun j => (hrho j).1) hratio hgamma
  have hbudget := S.density_budget_of_counts m hm hcard htau
  have hNDsum : IsNowhereDense (D+S.remainder) :=
    nowhereDense_of_omitted_rational_targets
      (hDcompact.add S.isCompact_remainder).isClosed htarget homit
  obtain ⟨d,hd⟩ := hDnonempty
  have hNDB : IsNowhereDense S.remainder :=
    nowhereDense_of_translate_subset hNDsum d (fun b hb => ⟨d,hd,b,hb,rfl⟩)
  exact ⟨S.remainder,S.isCompact_remainder,sdiff_subset,S.zero_mem_remainder,S.one_mem_remainder,
    S.remainder_measure_gt hgamma hgamma1 hlen,hNDsum,S.local_density hbudget,
    ⟨0,S.zero_mem_remainder⟩,S.perfect_remainder hbudget,hNDB⟩

#print axioms nowhereDense_of_translate_subset
#print axioms homogeneous_cantor_nowhere_dense_sum

end Cantor
