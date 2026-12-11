module

public import Cantor.InverseSpectral.HomogeneousPW.FiniteAllocation
public import Cantor.InverseSpectral.Realization.CriticalRoots
public import Cantor.Operators.FiniteBandSigns

/-! # Boundary allocation at the actual finite spectral critical points

The centers are the genuine zeros of the normalized critical polynomial.
The radii are their actual distances to the two endpoints of their gaps.
No regular spacing, midpoint condition or bound on the number of gaps is used.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory Cantor.InverseSpectral.HomogeneousPW
open scoped BigOperators ENNReal

variable {N : ℕ} (D : FiniteGapData N)

def criticalRadius (j : Fin N) : ℝ :=
  min (D.criticalRoot j-D.left j) (D.right j-D.criticalRoot j)

theorem criticalRadius_pos (j : Fin N) : 0<D.criticalRadius j :=
  lt_min (sub_pos.mpr (D.criticalRoot_mem j).1) (sub_pos.mpr (D.criticalRoot_mem j).2)

theorem criticalRadius_le_half_width (j : Fin N) :
    D.criticalRadius j≤(D.right j-D.left j)/2 := by
  have hl := min_le_left (D.criticalRoot j-D.left j) (D.right j-D.criticalRoot j)
  have hr := min_le_right (D.criticalRoot j-D.left j) (D.right j-D.criticalRoot j)
  change D.criticalRadius j≤_ at hl hr
  linarith

theorem criticalInner_subset_gap (j : Fin N) :
    Ioo (D.criticalRoot j-D.criticalRadius j) (D.criticalRoot j+D.criticalRadius j)⊆
      Ioo (D.left j) (D.right j) := by
  intro x hx
  have hl := min_le_left (D.criticalRoot j-D.left j) (D.right j-D.criticalRoot j)
  have hr := min_le_right (D.criticalRoot j-D.left j) (D.right j-D.criticalRoot j)
  change D.criticalRadius j≤_ at hl hr
  constructor <;> linarith [hx.1,hx.2]

theorem criticalInner_pairwise_disjoint : Pairwise (fun i j => Disjoint
    (Ioo (D.criticalRoot i-D.criticalRadius i) (D.criticalRoot i+D.criticalRadius i))
    (Ioo (D.criticalRoot j-D.criticalRadius j) (D.criticalRoot j+D.criticalRadius j))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hi := D.criticalInner_subset_gap i hxi
  have hj := D.criticalInner_subset_gap j hxj
  rcases lt_or_gt_of_ne hij with h | h
  · have hs := D.separated i j h
    linarith [hi.2,hj.1]
  · have hs := D.separated j i h
    linarith [hj.2,hi.1]

theorem left_mem_finiteBands (j : Fin N) : D.left j∈D.finiteBands := by
  refine ⟨(D.left_pos j).le,?_⟩
  intro h
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · linarith [D.separated k j hlt,hk.2]
  · exact hk.1.false
  · linarith [D.separated j k hgt,D.width_pos j,hk.1]

theorem right_mem_finiteBands (j : Fin N) : D.right j∈D.finiteBands := by
  refine ⟨((D.left_pos j).trans (D.width_pos j)).le,?_⟩
  intro h
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · linarith [D.separated k j hlt,D.width_pos j,hk.2]
  · exact hk.2.false
  · linarith [D.separated j k hgt,hk.1]

theorem exists_nearest_critical_endpoint (j : Fin N) :
    ∃y∈D.finiteBands, |y-D.criticalRoot j|=D.criticalRadius j := by
  by_cases h : D.criticalRoot j-D.left j≤D.right j-D.criticalRoot j
  · refine ⟨D.left j,D.left_mem_finiteBands j,?_⟩
    rw [criticalRadius,min_eq_left h,abs_of_neg (sub_neg.mpr (D.criticalRoot_mem j).1)]
    ring
  · refine ⟨D.right j,D.right_mem_finiteBands j,?_⟩
    rw [criticalRadius,min_eq_right (le_of_not_ge h),abs_of_pos (sub_pos.mpr (D.criticalRoot_mem j).2)]

theorem critical_doubled_mass {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀x∈D.finiteBands, ∀r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (D.finiteBands∩Ioo (x-r) (x+r))) (j : Fin N) :
    kappa*D.criticalRadius j≤volume.real
      (D.finiteBands∩doubledInterval D.criticalRoot D.criticalRadius j) := by
  obtain ⟨y,hy,hnear⟩ := D.exists_nearest_critical_endpoint j
  have hd := D.criticalRadius_pos j
  have hsub : D.finiteBands∩Ioo (y-D.criticalRadius j) (y+D.criticalRadius j)⊆
      D.finiteBands∩doubledInterval D.criticalRoot D.criticalRadius j := by
    intro x hx
    refine ⟨hx.1,?_⟩
    have hdist : |x-D.criticalRoot j|<2*D.criticalRadius j :=
      (abs_sub_le x y (D.criticalRoot j)).trans_lt (by
        rw [hnear]
        have hxy : |x-y|<D.criticalRadius j := abs_lt.mpr ⟨by linarith [hx.2.1],by linarith [hx.2.2]⟩
        linarith)
    exact ⟨by linarith [(abs_lt.mp hdist).1],by linarith [(abs_lt.mp hdist).2]⟩
  have hf : volume (D.finiteBands∩doubledInterval D.criticalRoot D.criticalRadius j)≠∞ :=
    measure_ne_top_of_subset inter_subset_right (by rw [volume_doubledInterval];exact ENNReal.ofReal_ne_top)
  have hmass := (hden y hy (D.criticalRadius j) hd).trans (measure_mono hsub)
  have hreal := ENNReal.toReal_mono hf hmass
  simpa only [Measure.real,ENNReal.toReal_ofReal (mul_nonneg hkappa.le hd.le)] using hreal

theorem exists_critical_boundary_allocation {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀x∈D.finiteBands, ∀r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (D.finiteBands∩Ioo (x-r) (x+r))) :
    ∃A : Fin N → Set ℝ,
      (∀j, MeasurableSet (A j) ∧
        A j⊆D.finiteBands∩doubledInterval D.criticalRoot D.criticalRadius j ∧
        kappa*D.criticalRadius j/2≤volume.real (A j)) ∧
      (∀x : ℝ, (∑j : Fin N, (A j).indicator (fun _ => (1:ℝ)) x)≤40/kappa) :=
  exists_boundary_allocation D.criticalRoot D.criticalRadius D.criticalRadius_pos
    D.criticalInner_pairwise_disjoint D.finiteBands D.isClosed_finiteBands.measurableSet
    hkappa (D.critical_doubled_mass hkappa hden)

#print axioms criticalRadius_pos
#print axioms criticalRadius_le_half_width
#print axioms criticalInner_subset_gap
#print axioms criticalInner_pairwise_disjoint
#print axioms left_mem_finiteBands
#print axioms right_mem_finiteBands
#print axioms exists_nearest_critical_endpoint
#print axioms critical_doubled_mass
#print axioms exists_critical_boundary_allocation

end Cantor.InverseSpectral.Realization.FiniteGapData
