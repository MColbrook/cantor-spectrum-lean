module

public import Cantor.InverseSpectral.Realization.FiniteBandLimit

/-! # Exact uniform trace limits from total mass and fixed width convergence

The manuscript's full trace bound needs the actual total corrected gap
budget and convergence of each fixed physical gap width. These imply
uniform trace tails directly. Individual strict gap expansion is not
needed and is not introduced as an additional proof obligation.

This proof reuses the Banach trace-series argument and compact-flow
interface of `FiniteBandLimit.lean`, replacing its individual expansion
step with the actual convergent finite prefix mass.
-/

@[expose] public section

namespace Cantor.InverseSpectral.Realization

open Filter
open scoped Topology BigOperators BoundedContinuousFunction

section Banach

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem finiteBandTrace_tail_bound_of_total_mass
    (f : ℕ → ℕ → E) (bandGap : ℕ → ℕ → ℝ) {G : ℝ}
    (hbound : ∀ N j, j<N → ‖f N j‖ ≤ bandGap N j)
    (htotal : ∀ N, ∑ j ∈ Finset.range N, bandGap N j ≤ G)
    {J N : ℕ} (hJN : J≤N) :
    ‖(∑ j ∈ Finset.range N, f N j)-(∑ j ∈ Finset.range J, f N j)‖ ≤
      G-(∑ j ∈ Finset.range J, bandGap N j) := by
  have hsubset : Finset.range J ⊆ Finset.range N := Finset.range_mono hJN
  rw [← Finset.sum_sdiff_eq_sub hsubset]
  calc
    ‖∑ j ∈ Finset.range N \ Finset.range J, f N j‖ ≤
        ∑ j ∈ Finset.range N \ Finset.range J, bandGap N j :=
      norm_sum_le_of_le _ (fun j hj => hbound N j
        (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1))
    _ = (∑ j ∈ Finset.range N, bandGap N j)-
        (∑ j ∈ Finset.range J, bandGap N j) := Finset.sum_sdiff_eq_sub hsubset
    _ ≤ _ := sub_le_sub_right (htotal N) _

theorem tendsto_finiteBandTrace_of_width_limits
    (f : ℕ → ℕ → E) (g : ℕ → E) (gap : ℕ → ℝ) (bandGap : ℕ → ℕ → ℝ)
    (hgap : Summable gap) (hg : ∀ j, ‖g j‖ ≤ gap j)
    (hlim : ∀ j, Tendsto (fun N => f N j) atTop (𝓝 (g j)))
    (hbound : ∀ N j, j<N → ‖f N j‖ ≤ bandGap N j)
    (hwidth : ∀ j, Tendsto (fun N => bandGap N j) atTop (𝓝 (gap j)))
    (htotal : ∀ N, ∑ j ∈ Finset.range N, bandGap N j ≤ ∑' j, gap j) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, f N j) atTop (𝓝 (∑' j, g j)) := by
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
  filter_upwards [eventually_ge_atTop J,hnear,hmass] with N hJN hN hmassN
  have hfirst := finiteBandTrace_tail_bound_of_total_mass f bandGap hbound htotal hJN
  have hlast : dist (∑ j ∈ Finset.range J, g j) (∑'j, g j) ≤ ∑'j, gap (j+J) := by
    rw [dist_eq_norm,norm_sub_rev]
    have heq := hgsum.sum_add_tsum_nat_add J
    have hsub : (∑'j, g j)-(∑ j ∈ Finset.range J, g j) = ∑'j, g (j+J) := by
      rw [sub_eq_iff_eq_add]
      exact heq.symm.trans (add_comm _ _)
    rw [hsub]
    exact tsum_of_norm_bounded ((summable_nat_add_iff J).mpr hgap).hasSum (fun j => hg (j+J))
  calc
    dist (∑ j ∈ Finset.range N, f N j) (∑'j, g j) ≤
        dist (∑ j ∈ Finset.range N, f N j) (∑ j ∈ Finset.range J, f N j)+
          dist (∑ j ∈ Finset.range J, f N j) (∑'j, g j) := dist_triangle _ _ _
    _ ≤ ((∑'j, gap j)-(∑ j ∈ Finset.range J, bandGap N j))+
        (dist (∑ j ∈ Finset.range J, f N j) (∑ j ∈ Finset.range J, g j)+
          dist (∑ j ∈ Finset.range J, g j) (∑'j, g j)) :=
      add_le_add (by simpa only [dist_eq_norm] using hfirst) (dist_triangle _ _ _)
    _ < epsilon := by linarith

end Banach

theorem bohrAlmostPeriodic_of_finiteBandCompactFlow_width_limits
    {G : ℕ → Type*} [∀ N, NormedAddCommGroup (G N)] [∀ N, CompactSpace (G N)]
    (A : ∀ N, ℝ →+ G N) (hA : ∀ N, Continuous (A N))
    (F : ∀ N, ℕ → G N →ᵇ ℝ) (g : ℕ → ℝ →ᵇ ℝ)
    (gap : ℕ → ℝ) (bandGap : ℕ → ℕ → ℝ) (hgap : Summable gap)
    (hg : ∀ j, ‖g j‖ ≤ gap j)
    (hlim : ∀ j, Tendsto (fun N => compactFlowPotential (A N) (hA N) (F N j)) atTop (𝓝 (g j)))
    (hbound : ∀ N j, j<N → ‖F N j‖ ≤ bandGap N j)
    (hwidth : ∀ j, Tendsto (fun N => bandGap N j) atTop (𝓝 (gap j)))
    (htotal : ∀ N, ∑ j ∈ Finset.range N, bandGap N j ≤ ∑'j, gap j) :
    Cantor.BohrAlmostPeriodic (∑'j, g j) := by
  apply bohrAlmostPeriodic_of_tendsto
    (F:=fun N => ∑ j ∈ Finset.range N, compactFlowPotential (A N) (hA N) (F N j))
  · intro N
    have heq : (∑ j ∈ Finset.range N, compactFlowPotential (A N) (hA N) (F N j)) =
        compactFlowPotential (A N) (hA N) (∑ j ∈ Finset.range N, F N j) := by
      ext x
      simp only [sum_apply,compactFlowPotential_apply]
    rw [heq]
    exact bohrAlmostPeriodic_compactFlow _ _ _
  · exact tendsto_finiteBandTrace_of_width_limits _ g gap bandGap hgap hg hlim
      (fun N j hj => (BoundedContinuousFunction.norm_compContinuous_le ..).trans (hbound N j hj)) hwidth htotal

#print axioms finiteBandTrace_tail_bound_of_total_mass
#print axioms tendsto_finiteBandTrace_of_width_limits
#print axioms bohrAlmostPeriodic_of_finiteBandCompactFlow_width_limits

end Cantor.InverseSpectral.Realization
