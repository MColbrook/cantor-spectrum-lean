module

public import Cantor.InverseSpectral.Realization.TraceSeries

/-!
# The corrected finite-band trace limit

Gesztesy--Yuditskii (2006), Lemma 2.6, expands every retained gap while
controlling their total length by the original total gap length. Individual
transformed gap lengths need not admit one common summable majorant. The
argument below therefore derives uniform tail control from expansion and
the total-mass inequality, then proves convergence in the Banach-space norm.

Only norm convergence of each fixed trace coordinate is used. Pointwise
convergence in the spatial variable does not meet that hypothesis.
-/

@[expose] public section

namespace Cantor.InverseSpectral.Realization

open Filter
open scoped Topology BigOperators BoundedContinuousFunction

section Banach

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Expanding the retained gaps and controlling total gap length controls
every remaining finite-band trace tail by the original summable gap tail. -/
theorem finiteBandTrace_tail_bound (f : ℕ → ℕ → E) (gap : ℕ → ℝ)
    (bandGap : ℕ → ℕ → ℝ) (hgap : Summable gap)
    (hbound : ∀ N j, j<N → ‖f N j‖ ≤ bandGap N j)
    (hexpand : ∀ N j, j<N → gap j ≤ bandGap N j)
    (htotal : ∀ N, ∑ j ∈ Finset.range N, bandGap N j ≤ ∑' j, gap j)
    {J N : ℕ} (hJN : J≤N) :
    ‖(∑ j ∈ Finset.range N, f N j)-(∑ j ∈ Finset.range J, f N j)‖ ≤
      ∑' j, gap (j+J) := by
  have hsubset : Finset.range J ⊆ Finset.range N := Finset.range_mono hJN
  rw [← Finset.sum_sdiff_eq_sub hsubset]
  calc
    ‖∑ j ∈ Finset.range N \ Finset.range J, f N j‖ ≤
        ∑ j ∈ Finset.range N \ Finset.range J, bandGap N j :=
      norm_sum_le_of_le _ fun j hj => hbound N j
        (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1)
    _ = (∑ j ∈ Finset.range N, bandGap N j)-
        (∑ j ∈ Finset.range J, bandGap N j) := Finset.sum_sdiff_eq_sub hsubset
    _ ≤ (∑' j, gap j)-(∑ j ∈ Finset.range J, gap j) := by
      have hprefix : (∑ j ∈ Finset.range J, gap j) ≤
          ∑ j ∈ Finset.range J, bandGap N j :=
        Finset.sum_le_sum fun j hj => hexpand N j
          ((Finset.mem_range.mp hj).trans_le hJN)
      linarith [htotal N]
    _ = ∑' j, gap (j+J) := by
      have heq := hgap.sum_add_tsum_nat_add J
      linarith

/-- The frequency-preserving finite-band trace sums converge uniformly when
their fixed coordinates converge uniformly and their gaps satisfy the actual
expansion/total-length inequalities of the corrected conformal construction. -/
theorem tendsto_finiteBandTrace (f : ℕ → ℕ → E) (g : ℕ → E)
    (gap : ℕ → ℝ) (bandGap : ℕ → ℕ → ℝ) (hgap : Summable gap)
    (hg : ∀ j, ‖g j‖ ≤ gap j)
    (hlim : ∀ j, Tendsto (fun N => f N j) atTop (𝓝 (g j)))
    (hbound : ∀ N j, j<N → ‖f N j‖ ≤ bandGap N j)
    (hexpand : ∀ N j, j<N → gap j ≤ bandGap N j)
    (htotal : ∀ N, ∑ j ∈ Finset.range N, bandGap N j ≤ ∑' j, gap j) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, f N j) atTop (𝓝 (∑' j, g j)) := by
  have hgsum : Summable g := hgap.of_norm_bounded hg
  rw [Metric.tendsto_nhds]
  intro epsilon hepsilon
  have htail : ∀ᶠ J in atTop, (∑' j, gap (j+J)) < epsilon/4 := by
    exact (tendsto_order.mp (tendsto_sum_nat_add gap)).2 _ (by linarith)
  obtain ⟨J,hJ⟩ := htail.exists
  have hprefix : Tendsto (fun N => ∑ j ∈ Finset.range J, f N j) atTop
      (𝓝 (∑ j ∈ Finset.range J, g j)) :=
    tendsto_finsetSum _ fun j _ => hlim j
  have hnear : ∀ᶠ N in atTop,
      dist (∑ j ∈ Finset.range J, f N j) (∑ j ∈ Finset.range J, g j) < epsilon/2 :=
    (Metric.tendsto_nhds.mp hprefix) _ (by linarith)
  filter_upwards [eventually_ge_atTop J, hnear] with N hJN hN
  have hfirst := finiteBandTrace_tail_bound f gap bandGap hgap hbound hexpand htotal hJN
  have hlast : dist (∑ j ∈ Finset.range J, g j) (∑' j, g j) ≤ ∑' j, gap (j+J) := by
    rw [dist_eq_norm, norm_sub_rev]
    have heq := hgsum.sum_add_tsum_nat_add J
    have hsub : (∑' j, g j)-(∑ j ∈ Finset.range J, g j) = ∑' j, g (j+J) := by
      rw [sub_eq_iff_eq_add]
      exact heq.symm.trans (add_comm _ _)
    rw [hsub]
    exact tsum_of_norm_bounded ((summable_nat_add_iff J).mpr hgap).hasSum fun j => hg (j+J)
  calc
    dist (∑ j ∈ Finset.range N, f N j) (∑' j, g j) ≤
        dist (∑ j ∈ Finset.range N, f N j) (∑ j ∈ Finset.range J, f N j) +
          dist (∑ j ∈ Finset.range J, f N j) (∑' j, g j) := dist_triangle _ _ _
    _ ≤ (∑' j, gap (j+J)) +
        (dist (∑ j ∈ Finset.range J, f N j) (∑ j ∈ Finset.range J, g j) +
          dist (∑ j ∈ Finset.range J, g j) (∑' j, g j)) :=
      add_le_add (by simpa only [dist_eq_norm] using hfirst) (dist_triangle _ _ _)
    _ < epsilon := by linarith

end Banach

/-- The corrected analytic approximation implies actual Bohr almost
periodicity. Each finite-band potential is observed on its own compact
linear flow, and the limit is in the actual whole-line supremum norm. -/
theorem bohrAlmostPeriodic_of_finiteBandCompactFlow
    {G : ℕ → Type*} [∀ N, NormedAddCommGroup (G N)] [∀ N, CompactSpace (G N)]
    (A : ∀ N, ℝ →+ G N) (hA : ∀ N, Continuous (A N))
    (F : ∀ N, ℕ → G N →ᵇ ℝ) (g : ℕ → ℝ →ᵇ ℝ)
    (gap : ℕ → ℝ) (bandGap : ℕ → ℕ → ℝ) (hgap : Summable gap)
    (hg : ∀ j, ‖g j‖ ≤ gap j)
    (hlim : ∀ j, Tendsto (fun N => compactFlowPotential (A N) (hA N) (F N j))
      atTop (𝓝 (g j)))
    (hbound : ∀ N j, j<N → ‖F N j‖ ≤ bandGap N j)
    (hexpand : ∀ N j, j<N → gap j ≤ bandGap N j)
    (htotal : ∀ N, ∑ j ∈ Finset.range N, bandGap N j ≤ ∑' j, gap j) :
    BohrAlmostPeriodic (∑' j, g j) := by
  apply bohrAlmostPeriodic_of_tendsto
    (F := fun N => ∑ j ∈ Finset.range N, compactFlowPotential (A N) (hA N) (F N j))
  · intro N
    have heq : (∑ j ∈ Finset.range N, compactFlowPotential (A N) (hA N) (F N j)) =
        compactFlowPotential (A N) (hA N) (∑ j ∈ Finset.range N, F N j) := by
      ext x
      simp only [sum_apply, compactFlowPotential_apply]
    rw [heq]
    exact bohrAlmostPeriodic_compactFlow _ _ _
  · exact tendsto_finiteBandTrace _ g gap bandGap hgap hg hlim
      (fun N j hj => (BoundedContinuousFunction.norm_compContinuous_le ..).trans (hbound N j hj))
      hexpand htotal

#print axioms finiteBandTrace_tail_bound
#print axioms tendsto_finiteBandTrace
#print axioms bohrAlmostPeriodic_of_finiteBandCompactFlow

end Cantor.InverseSpectral.Realization
