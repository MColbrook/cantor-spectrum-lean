module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.Monoid

/-! # Passing the actual finite height budget through componentwise limits

The lengths of the finite rows may grow along an arbitrary cofinal
subsequence. Nonnegativity and the genuine uniform row budget imply
summability of the componentwise limiting heights.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.HomogeneousPW

open Filter
open scoped Topology BigOperators

theorem summable_of_nonneg_cofinal_row_budget {H : ℕ→ℕ→ℝ} {ell : ℕ→ℕ}
    (hell : Tendsto ell atTop atTop) (hH : ∀n j,0≤H n j) {K : ℝ}
    (hbudget : ∀n,(∑j∈Finset.range (ell n),H n j)≤K)
    {h : ℕ→ℝ} (hlim : ∀j,Tendsto (fun n=>H n j) atTop (𝓝 (h j))) :
    Summable h ∧ (∑'j,h j)≤K := by
  have hh (j:ℕ) : 0≤h j:=le_of_tendsto_of_tendsto tendsto_const_nhds (hlim j)
    (Filter.Eventually.of_forall (fun n=>hH n j))
  have hprefix (m:ℕ) : (∑j∈Finset.range m,h j)≤K := by
    apply le_of_tendsto (tendsto_finsetSum _ (fun j _=>hlim j))
    filter_upwards [hell.eventually_ge_atTop m] with n hn
    apply le_trans _ (hbudget n)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun j _ _=>hH n j)
  exact ⟨summable_of_sum_range_le hh hprefix,Real.tsum_le_of_sum_range_le hh hprefix⟩

#print axioms summable_of_nonneg_cofinal_row_budget

end Cantor.InverseSpectral.HomogeneousPW
