module

public import Cantor.InverseSpectral.DirectCauchy.GapDivisorIteration.InfiniteProduct

/-! # The actual disjoint-gap budget discharges the product inputs

Distinct reference points and summable node displacements are derived
from disjoint open gaps and their genuine summable lengths. They are
not additional assumptions on the source divisor construction.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Set TauCeti
open scoped Topology BigOperators

theorem gap_references_injective {a b c : ℕ→ℝ}
    (hdisj : Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (hc : ∀j,c j∈Ioo (a j) (b j)) : Function.Injective c := by
  intro i j heq
  by_contra hij
  exact Set.disjoint_left.mp (hdisj hij) (hc i) (heq.symm ▸ hc j)

theorem summable_gap_node_displacements {a b c x : ℕ→ℝ}
    (hc : ∀j,c j∈Ioo (a j) (b j)) (hx : ∀j,x j∈Icc (a j) (b j))
    (hs : Summable (fun j => b j-a j)) : Summable (fun j => |c j-x j|) := by
  apply hs.of_nonneg_of_le (fun j => abs_nonneg _)
  intro j
  rw [abs_le]
  constructor <;> linarith [(hc j).1,(hc j).2,(hx j).1,(hx j).2]

theorem exists_probability_cauchy_product_from_summable_disjoint_gaps
    {mu : Measure ℝ} [IsProbabilityMeasure mu] {K : Set ℝ}
    (hK : IsCompact K) (hsupport : mu Kᶜ=0) {a b c x : ℕ→ℝ}
    (hnull : ∀j,mu (Ioo (a j) (b j))=0)
    (hdisj : Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (hc : ∀j,c j∈Ioo (a j) (b j)) (hx : ∀j,x j∈Icc (a j) (b j))
    (hzero : ∀j,resolventTransform mu (c j:ℂ)=0)
    (hs : Summable (fun j => b j-a j)) :
    ∃nu : ProbabilityMeasure ℝ,(nu:Measure ℝ) Kᶜ=0 ∧
      ∀z : ℂ,z.im≠0 → resolventTransform (nu:Measure ℝ) z=
        (∏'j,(z-(x j:ℂ))/(z-(c j:ℂ)))*resolventTransform mu z :=
  exists_probability_cauchy_transform_infinite_divisor_product hK hsupport hnull hc hx
    (gap_references_injective hdisj hc) hzero (summable_gap_node_displacements hc hx hs)

#print axioms gap_references_injective
#print axioms summable_gap_node_displacements
#print axioms exists_probability_cauchy_product_from_summable_disjoint_gaps

end Cantor.InverseSpectral.DirectCauchy
