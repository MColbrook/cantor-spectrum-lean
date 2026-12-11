module

public import Cantor.Operators.FiniteBandSigns

/-! # Every point of the actual finite spectral set lies in a genuine band interval

Strict separation of the finitely many open gaps excludes isolated
spectral points, including at the spectral bottom and all endpoints.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set Metric
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem finiteBands_local_interval {x : ℝ} (hx : x∈D.finiteBands) :
    ∃a b : ℝ,a<b ∧ x∈Icc a b ∧ Icc a b⊆D.finiteBands := by
  classical
  have hx0 : 0≤x := hx.1
  have hout (j : Fin N) : x≤D.left j ∨ D.right j≤x := by
    by_contra! h
    exact hx.2 (mem_iUnion.mpr ⟨j,h⟩)
  by_cases heq : ∃k : Fin N,x=D.left k
  · obtain ⟨k,hk⟩ := heq
    have hxp : 0<x := hk ▸ D.left_pos k
    have hright (j : Fin N) : D.right j≠x := by
      rw [hk]
      rcases lt_trichotomy j k with hj|hj|hj
      · exact (D.separated j k hj).ne
      · subst j
        exact (D.width_pos k).ne'
      · exact ((D.width_pos k).trans (D.separated k j hj) |>.trans (D.width_pos j)).ne'
    let U : Set ℝ := Ioi 0∩⋂j : Fin N, if D.right j<x then Ioi (D.right j) else univ
    have hU : IsOpen U := isOpen_Ioi.inter (isOpen_iInter_of_finite fun j=>by
      split_ifs <;> first | exact isOpen_Ioi | exact isOpen_univ)
    have hxU : x∈U := ⟨hxp,mem_iInter.mpr fun j=>by split_ifs with h <;> simp [h]⟩
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU x hxU
    refine ⟨x-ε/2,x,by linarith,⟨by linarith,le_rfl⟩,?_⟩
    intro y hy
    have hyU : y∈U := hball (by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hy.1,hy.2])
    refine ⟨hyU.1.le,?_⟩
    intro hygap
    obtain ⟨j,hj⟩ := mem_iUnion.mp hygap
    have hyj := mem_iInter.mp hyU.2 j
    by_cases hr : D.right j<x
    · rw [if_pos hr] at hyj
      exact (not_lt_of_ge hyj.le) hj.2
    · have hleft : x≤D.left j := (hout j).resolve_right (fun h=>hr (lt_of_le_of_ne h (hright j)))
      exact (not_lt_of_ge (hy.2.trans hleft)) hj.1
  · have hnleft (j : Fin N) : x≠D.left j := fun h=>heq ⟨j,h⟩
    let U : Set ℝ := ⋂j : Fin N, if x<D.left j then Iio (D.left j) else univ
    have hU : IsOpen U := isOpen_iInter_of_finite fun j=>by
      split_ifs <;> first | exact isOpen_Iio | exact isOpen_univ
    have hxU : x∈U := mem_iInter.mpr fun j=>by split_ifs with h <;> simp [h]
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU x hxU
    refine ⟨x,x+ε/2,by linarith,⟨le_rfl,by linarith⟩,?_⟩
    intro y hy
    have hyU : y∈U := hball (by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hy.1,hy.2])
    refine ⟨hx0.trans hy.1,?_⟩
    intro hygap
    obtain ⟨j,hj⟩ := mem_iUnion.mp hygap
    have hyj := mem_iInter.mp hyU j
    by_cases hl : x<D.left j
    · rw [if_pos hl] at hyj
      exact (not_lt_of_ge hyj.le) hj.1
    · have hright : D.right j≤x := (hout j).resolve_left (fun h=>hl (lt_of_le_of_ne h (hnleft j)))
      exact (not_lt_of_ge (hright.trans hy.1)) hj.2

#print axioms finiteBands_local_interval

end Cantor.InverseSpectral.Realization.FiniteGapData
