module

public import Cantor.InverseSpectral.Realization.FiniteBandLimitByMass

/-! # Uniform trace convergence along arbitrary growing finite genera

This adapts the already checked total-mass argument in
`Realization.FiniteBandLimitByMass` to an actual subsequence of genera.
The cutoff is the genuine finite genus M(n), rather than the index n.
No individual gap-expansion hypothesis is needed.
-/

@[expose] public section

namespace Cantor.InverseSpectral.InfiniteAbel

open Filter
open scoped Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

omit [CompleteSpace E] in
 theorem variableBandTrace_tail_bound (f : ℕ → E) (bandGap : ℕ → ℝ) {G : ℝ} {M J : ℕ}
    (hbound : ∀ j, j<M → ‖f j‖ ≤ bandGap j)
    (htotal : ∑ j ∈ Finset.range M, bandGap j ≤ G) (hJM : J≤M) :
    ‖(∑ j ∈ Finset.range M, f j)-(∑ j ∈ Finset.range J, f j)‖ ≤
      G-(∑ j ∈ Finset.range J, bandGap j) := by
  have hsubset : Finset.range J ⊆ Finset.range M := Finset.range_mono hJM
  rw [← Finset.sum_sdiff_eq_sub hsubset]
  calc
    ‖∑ j ∈ Finset.range M \ Finset.range J, f j‖ ≤
        ∑ j ∈ Finset.range M \ Finset.range J, bandGap j :=
      norm_sum_le_of_le _ (fun j hj => hbound j
        (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1))
    _ = (∑ j ∈ Finset.range M, bandGap j)-
        (∑ j ∈ Finset.range J, bandGap j) := Finset.sum_sdiff_eq_sub hsubset
    _ ≤ _ := sub_le_sub_right htotal _

theorem tendsto_variableBandTrace_of_width_limits
    (M : ℕ → ℕ) (hM : Tendsto M atTop atTop)
    (f : ℕ → ℕ → E) (g : ℕ → E) (gap : ℕ → ℝ) (bandGap : ℕ → ℕ → ℝ)
    (hgap : Summable gap) (hg : ∀ j, ‖g j‖ ≤ gap j)
    (hlim : ∀ j, Tendsto (fun N => f N j) atTop (𝓝 (g j)))
    (hbound : ∀ N j, j<M N → ‖f N j‖ ≤ bandGap N j)
    (hwidth : ∀ j, Tendsto (fun N => bandGap N j) atTop (𝓝 (gap j)))
    (htotal : ∀ N, ∑ j ∈ Finset.range (M N), bandGap N j ≤ ∑' j, gap j) :
    Tendsto (fun N => ∑ j ∈ Finset.range (M N), f N j) atTop (𝓝 (∑' j, g j)) := by
  have hgsum : Summable g := hgap.of_norm_bounded hg
  rw [Metric.tendsto_nhds]
  intro epsilon hepsilon
  have htail : ∀ᶠ J in atTop, (∑' j, gap (j+J)) < epsilon/4 :=
    (tendsto_order.mp (tendsto_sum_nat_add gap)).2 _ (by linarith)
  obtain ⟨J,hJ⟩ := htail.exists
  have hprefix : Tendsto (fun N => ∑ j ∈ Finset.range J, f N j) atTop
      (𝓝 (∑ j ∈ Finset.range J, g j)) := tendsto_finsetSum _ (fun j _ => hlim j)
  have hnear : ∀ᶠ N in atTop,
      dist (∑ j ∈ Finset.range J, f N j) (∑ j ∈ Finset.range J, g j) < epsilon/3 :=
    (Metric.tendsto_nhds.mp hprefix) _ (by linarith)
  have hwidthPrefix : Tendsto (fun N => ∑ j ∈ Finset.range J, bandGap N j) atTop
      (𝓝 (∑ j ∈ Finset.range J, gap j)) := tendsto_finsetSum _ (fun j _ => hwidth j)
  have hmassLimit : Tendsto (fun N => (∑'j, gap j)-(∑ j ∈ Finset.range J, bandGap N j))
      atTop (𝓝 (∑'j, gap (j+J))) := by
    have heq : (∑'j, gap j)-(∑ j ∈ Finset.range J, gap j) = ∑'j, gap (j+J) := by
      have h := hgap.sum_add_tsum_nat_add J
      linarith
    simpa only [heq] using hwidthPrefix.const_sub (∑'j, gap j)
  have hmass : ∀ᶠ N in atTop,
      (∑'j, gap j)-(∑ j ∈ Finset.range J, bandGap N j) < epsilon/3 :=
    hmassLimit.eventually (gt_mem_nhds (by linarith [hJ]))
  filter_upwards [hM.eventually (eventually_ge_atTop J),hnear,hmass] with N hJN hN hmassN
  have hfirst := variableBandTrace_tail_bound (f N) (bandGap N) (hbound N) (htotal N) hJN
  have hlast : dist (∑ j ∈ Finset.range J, g j) (∑'j, g j) ≤ ∑'j, gap (j+J) := by
    rw [dist_eq_norm,norm_sub_rev]
    have heq := hgsum.sum_add_tsum_nat_add J
    have hsub : (∑'j, g j)-(∑ j ∈ Finset.range J, g j) = ∑'j, g (j+J) := by
      rw [sub_eq_iff_eq_add]
      exact heq.symm.trans (add_comm _ _)
    rw [hsub]
    exact tsum_of_norm_bounded ((summable_nat_add_iff J).mpr hgap).hasSum (fun j => hg (j+J))
  calc
    dist (∑ j ∈ Finset.range (M N), f N j) (∑'j, g j) ≤
        dist (∑ j ∈ Finset.range (M N), f N j) (∑ j ∈ Finset.range J, f N j)+
          dist (∑ j ∈ Finset.range J, f N j) (∑'j, g j) := dist_triangle _ _ _
    _ ≤ ((∑'j, gap j)-(∑ j ∈ Finset.range J, bandGap N j))+
        (dist (∑ j ∈ Finset.range J, f N j) (∑ j ∈ Finset.range J, g j)+
          dist (∑ j ∈ Finset.range J, g j) (∑'j, g j)) :=
      add_le_add (by simpa only [dist_eq_norm] using hfirst) (dist_triangle _ _ _)
    _ < epsilon := by linarith


#print axioms variableBandTrace_tail_bound
#print axioms tendsto_variableBandTrace_of_width_limits

end Cantor.InverseSpectral.InfiniteAbel