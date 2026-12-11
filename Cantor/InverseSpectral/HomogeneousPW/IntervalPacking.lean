module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Tactic

/-! # The finite interval packing used in homogeneous-boundary allocation

The geometric step of Jones--Marshall (1985), Lemma 3.2: disjoint inner
intervals with radius at most r whose doubled intervals meet a fixed doubled
interval fit inside a radius-5r interval. Their doubled lengths sum to at
most 20r. This is a geometric auxiliary, not the Parreau--Widom theorem.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory
open scoped BigOperators

variable {J : Type*} [DecidableEq J]

theorem sum_diameters_le_of_disjoint (S : Finset J) (c r : J → ℝ)
    (hr : ∀ j∈S, 0≤r j)
    (hd : (S : Set J).PairwiseDisjoint (fun j => Ioo (c j-r j) (c j+r j)))
    {a b : ℝ} (hab : a≤b)
    (hsub : ∀ j∈S, Ioo (c j-r j) (c j+r j)⊆Ioo a b) :
    ∑ j∈S, 2*r j≤b-a := by
  have hmass : (∑ j∈S, ENNReal.ofReal (2*r j))≤ENNReal.ofReal (b-a) := by
    calc
      _ = volume (⋃j∈S, Ioo (c j-r j) (c j+r j)) := by
        rw [measure_biUnion_finset hd (fun _ _ => measurableSet_Ioo)]
        congr 1
        funext j
        rw [Real.volume_Ioo]
        congr 1
        ring
      _ ≤ volume (Ioo a b) := measure_mono (iUnion₂_subset hsub)
      _ = _ := Real.volume_Ioo
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j hj => mul_nonneg (by norm_num) (hr j hj))] at hmass
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hab)).mp hmass

theorem inner_subset_radius_five {c d r s : ℝ} (hr : 0<r) (hs : 0<s) (hsr : s≤r)
    (hmeet : (Ioo (d-2*s) (d+2*s)∩Ioo (c-2*r) (c+2*r)).Nonempty) :
    Ioo (d-s) (d+s)⊆Ioo (c-5*r) (c+5*r) := by
  obtain ⟨x,hxd,hxc⟩ := hmeet
  intro y hy
  constructor <;> linarith [hxd.1,hxd.2,hxc.1,hxc.2,hy.1,hy.2]

theorem sum_doubled_diameters_near (S : Finset J) (c r : J → ℝ)
    (hr : ∀ j∈S, 0<r j)
    (hd : (S : Set J).PairwiseDisjoint (fun j => Ioo (c j-r j) (c j+r j)))
    {x R : ℝ} (hR : 0<R)
    (hsmall : ∀ j∈S, r j≤R)
    (hmeet : ∀ j∈S,
      (Ioo (c j-2*r j) (c j+2*r j)∩Ioo (x-2*R) (x+2*R)).Nonempty) :
    ∑ j∈S, 4*r j≤20*R := by
  have hpack := sum_diameters_le_of_disjoint S c r (fun j hj => (hr j hj).le) hd
    (by linarith : x-5*R≤x+5*R)
    (fun j hj => inner_subset_radius_five hR (hr j hj) (hsmall j hj) (hmeet j hj))
  have heq : (∑ j∈S, 4*r j)=2*(∑ j∈S, 2*r j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heq]
  linarith

#print axioms sum_diameters_le_of_disjoint
#print axioms inner_subset_radius_five
#print axioms sum_doubled_diameters_near

end Cantor.InverseSpectral.HomogeneousPW
