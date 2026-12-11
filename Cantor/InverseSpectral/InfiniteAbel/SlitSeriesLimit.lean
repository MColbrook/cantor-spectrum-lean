module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-! # Tannery limits with one exceptional summand

One summand may have its own finite full one-sided limit. All remaining
summands have an actual common summable bound near the slit point.
The resulting sums have genuine full one-sided limits and summable
boundary values. This uses Mathlib's Tannery theorem (David Loeffler).
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set UpperHalfPlane
open scoped Topology

theorem tsum_tendsto_of_one_exception {α : Type*} {l : Filter α} [l.NeBot]
    {f : α→ℕ→ℂ} {a : ℕ→ℂ} {m : ℕ→ℝ} (hm : Summable m) (hm0 : ∀j,0≤m j)
    (k : ℕ) (ha : ∀j,Tendsto (f · j) l (𝓝 (a j)))
    (hb : ∀ᶠz in l,∀j,j≠k → ‖f z j‖≤m j) :
    Summable a ∧ Tendsto (fun z=>∑'j,f z j) l (𝓝 (∑'j,a j)) := by
  classical
  let bound : ℕ→ℝ := fun j=>m j+if j=k then ‖a k‖+1 else 0
  have hsingle : Summable (fun j : ℕ=>if j=k then ‖a k‖+1 else 0) := by
    apply summable_of_hasFiniteSupport
    apply (Set.finite_singleton k).subset
    intro j hj
    by_contra hn
    have hne : j≠k := by simpa only [mem_singleton_iff] using hn
    change (if j=k then ‖a k‖+1 else 0)≠0 at hj
    exact hj (by rw [if_neg hne])
  have hsum : Summable bound := hm.add hsingle
  have hnorm : ∀ᶠz in l,‖f z k‖≤‖a k‖+1 :=
    ((ha k).norm.eventually (gt_mem_nhds (lt_add_one _))).mono (fun z hz=>hz.le)
  have hbound : ∀ᶠz in l,∀j,‖f z j‖≤bound j := by
    filter_upwards [hb,hnorm] with z hz hzk j
    by_cases hj : j=k
    · subst j
      exact hzk.trans (by dsimp only [bound];rw [if_pos rfl];linarith [hm0 k])
    · simpa only [bound,ite_eq_right hj,add_zero] using hz j hj
  have hlim : ∀j,‖a j‖≤bound j := fun j=>le_of_tendsto ((ha j).norm)
    (hbound.mono (fun z hz=>hz j))
  exact ⟨hsum.of_norm_bounded hlim,tendsto_tsum_of_dominated_convergence hsum ha hbound⟩

#print axioms tsum_tendsto_of_one_exception

end Cantor.InverseSpectral.InfiniteAbel
