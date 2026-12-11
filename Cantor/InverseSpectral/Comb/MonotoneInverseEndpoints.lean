module

public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Genuine one-sided inverse limits at a plateau

If the exact fiber of a monotone real function is `[a,b]`, any actual
right inverse approaches `a` from target values below the plateau and
`b` from values above it. A right-inverse identity is required only
eventually on the corresponding one-sided approach. Global continuity,
inverse continuity and compactness or boundedness of the inverse are
not premises: the exact fiber and monotonicity give the epsilon traps.
-/

@[expose] public section

namespace Cantor.InverseSpectral.Comb

open Set Filter Metric
open scoped Topology

theorem tendsto_right_inverse_at_plateau_left {r q : ℝ → ℝ} {a b u : ℝ}
    (hr : Monotone r) (hab : a ≤ b)
    (hfiber : ∀x : ℝ,r x = u ↔ x ∈ Icc a b)
    (hq : ∀ᶠv : ℝ in 𝓝[<] u,r (q v) = v) :
    Tendsto q (𝓝[<] u) (𝓝 a) := by
  have ha : r a = u := (hfiber a).mpr ⟨le_rfl,hab⟩
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  have hleft : r (a-epsilon) < u := by
    have hle : r (a-epsilon) ≤ u := by
      rw [← ha]
      exact hr (by linarith)
    apply lt_of_le_of_ne hle
    intro heq
    have h := (hfiber (a-epsilon)).mp heq
    linarith [h.1]
  filter_upwards [hq,Ioo_mem_nhdsLT hleft] with v hv hvmem
  have hqa : q v < a := by
    by_contra hn
    have h := hr (le_of_not_gt hn)
    rw [ha,hv] at h
    exact hvmem.2.not_ge h
  have hqa' : a-epsilon < q v := by
    by_contra hn
    have h := hr (le_of_not_gt hn)
    rw [hv] at h
    exact hvmem.1.not_ge h
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem tendsto_right_inverse_at_plateau_right {r q : ℝ → ℝ} {a b u : ℝ}
    (hr : Monotone r) (hab : a ≤ b)
    (hfiber : ∀x : ℝ,r x = u ↔ x ∈ Icc a b)
    (hq : ∀ᶠv : ℝ in 𝓝[>] u,r (q v) = v) :
    Tendsto q (𝓝[>] u) (𝓝 b) := by
  have hb : r b = u := (hfiber b).mpr ⟨hab,le_rfl⟩
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  have hright : u < r (b+epsilon) := by
    have hle : u ≤ r (b+epsilon) := by
      rw [← hb]
      exact hr (by linarith)
    apply lt_of_le_of_ne hle
    intro heq
    have h := (hfiber (b+epsilon)).mp heq.symm
    linarith [h.2]
  filter_upwards [hq,Ioo_mem_nhdsGT hright] with v hv hvmem
  have hqb : b < q v := by
    by_contra hn
    have h := hr (le_of_not_gt hn)
    rw [hb,hv] at h
    exact hvmem.1.not_ge h
  have hqb' : q v < b+epsilon := by
    by_contra hn
    have h := hr (le_of_not_gt hn)
    rw [hv] at h
    exact hvmem.2.not_ge h
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

#print axioms tendsto_right_inverse_at_plateau_left
#print axioms tendsto_right_inverse_at_plateau_right

end Cantor.InverseSpectral.Comb
