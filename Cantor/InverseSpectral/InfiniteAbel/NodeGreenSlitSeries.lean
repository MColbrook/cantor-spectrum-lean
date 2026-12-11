module

public import Cantor.InverseSpectral.InfiniteAbel.GapGreenBoundaryBounds
public import Cantor.InverseSpectral.InfiniteAbel.SlitSeriesLimit
public import Cantor.InverseSpectral.InfiniteAbel.SourceKernelBranch

/-! # Full actual slit limits of the signed node Green series

The actual common-disc bound controls every other-gap term on both
sides. The one same-gap term has a genuine full additive limit.
Tannery's theorem therefore permits the infinite sum at the slit point,
and the exact additive Green periods survive the limit. No boundary
limit or character identity is supplied as a hypothesis.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter Metric MeasureTheory Set TauCeti UpperHalfPlane
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem exists_actual_nodeGreenLog_full_slit_limits (theta : Divisors ℕ) (k : ℕ) {r : ℝ}
    (hr : r∈(d.enumeration k).carrier)
    (hown : gapNode (d.enumeration k).left (d.enumeration k).right (theta k)≠r) :
    ∃a b : ℕ→ℂ,Summable a ∧ Summable b ∧
      Tendsto (d.nodeGreenLog hE hmin hU theta) (𝓝[upperHalfPlaneSet] (r : ℂ)) (𝓝 (∑'j,a j)) ∧
      Tendsto (d.nodeGreenLog hE hmin hU theta) (𝓝[{z : ℂ|z.im<0}] (r : ℂ)) (𝓝 (∑'j,b j)) ∧
      ∀j,b j-a j=divisorSheetSign (theta j)*(2*Real.pi*I*
        ((infiniteCoordinateFamily hE hmin hU d.enumeration d.original d.labels
          d.original_left d.original_right d.densityConstant_pos d.densityConstant_le_one d.density k
          (gapNode (d.enumeration j).left (d.enumeration j).right (theta j) : ℂ) : ℂ)+
          (if gapNode (d.enumeration j).left (d.enumeration j).right (theta j)<r then (1 : ℝ) else 0)-1)) := by
  classical
  let p : ℕ→ℝ := fun j=>gapNode (d.enumeration j).left (d.enumeration j).right (theta j)
  have hp (j : ℕ) : p j∈Icc (d.enumeration j).left (d.enumeration j).right :=
    gapNode_mem_Icc (d.enumeration j).left_lt_right.le (theta j)
  have hpr (j : ℕ) : p j≠r := by
    by_cases hj : j=k
    · subst j;exact hown
    · intro heq
      have hne : d.enumeration j≠d.enumeration k := fun heq=>hj (d.enumeration.injective heq)
      exact closed_gap_node_not_other_gap hne (hp j) (heq ▸ hr)
  choose a0 b0 ha0 hb0 hperiod using fun j=>d.exists_gapGreenLog_additive_jump hE hmin hU k j (hp j) hr (hpr j)
  let a : ℕ→ℂ := fun j=>divisorSheetSign (theta j)*a0 j
  let b : ℕ→ℂ := fun j=>divisorSheetSign (theta j)*b0 j
  have hterm (j : ℕ) (z : ℂ) : d.nodeGreenTerm hE hmin hU j theta z=
      divisorSheetSign (theta j)*d.gapGreenLog hE hmin hU j (p j) (hp j) z := rfl
  have ha (j : ℕ) : Tendsto (fun z=>d.nodeGreenTerm hE hmin hU j theta z)
      (𝓝[upperHalfPlaneSet] (r : ℂ)) (𝓝 (a j)) := by
    simpa only [hterm] using (ha0 j).const_mul (divisorSheetSign (theta j))
  have hb (j : ℕ) : Tendsto (fun z=>d.nodeGreenTerm hE hmin hU j theta z)
      (𝓝[{z : ℂ|z.im<0}] (r : ℂ)) (𝓝 (b j)) := by
    simpa only [hterm] using (hb0 j).const_mul (divisorSheetSign (theta j))
  obtain ⟨R,hR,m,hm,hm0,hbound⟩ := d.exists_summable_two_sided_gapGreenLog_bound hE hmin hU k hr
  have hnear : ball (r : ℂ) R∈𝓝 (r : ℂ) := Metric.ball_mem_nhds _ hR
  have hboundU : ∀ᶠz in 𝓝[upperHalfPlaneSet] (r : ℂ),
      ∀j,j≠k → ‖d.nodeGreenTerm hE hmin hU j theta z‖≤m j := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hnear,self_mem_nhdsWithin] with z hz hzu j hj
    rw [hterm,norm_divisorSheetSign_mul]
    exact hbound j hj (p j) (hp j) z hz (ne_of_gt hzu)
  have hboundD : ∀ᶠz in 𝓝[{z : ℂ|z.im<0}] (r : ℂ),
      ∀j,j≠k → ‖d.nodeGreenTerm hE hmin hU j theta z‖≤m j := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hnear,self_mem_nhdsWithin] with z hz hzd j hj
    rw [hterm,norm_divisorSheetSign_mul]
    exact hbound j hj (p j) (hp j) z hz (ne_of_lt hzd)
  haveI : (𝓝[{z : ℂ|z.im<0}] (r : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by simp)
  obtain ⟨has,hlimA⟩ := tsum_tendsto_of_one_exception hm hm0 k ha hboundU
  obtain ⟨hbs,hlimB⟩ := tsum_tendsto_of_one_exception hm hm0 k hb hboundD
  refine ⟨a,b,has,hbs,hlimA,hlimB,?_⟩
  intro j
  change divisorSheetSign (theta j)*b0 j-divisorSheetSign (theta j)*a0 j=_
  rw [←mul_sub,hperiod]

#print axioms exists_actual_nodeGreenLog_full_slit_limits

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
