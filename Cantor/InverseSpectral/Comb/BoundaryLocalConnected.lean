module

public import Cantor.InverseSpectral.Comb.BoundaryPaths
public import Mathlib.Topology.Connected.LocallyPathConnected

/-! # Local path connectivity of the actual comb boundary

At real points the actual boundary-ball sections are path connected.
Above the real axis, local finiteness of the slits isolates the one vertical
line containing the point, whose boundary slice is an interval.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Filter
open scoped Topology

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem convex_boundary_vertical_slice (x : ℝ) :
    Convex ℝ (D.boundary ∩ {w : ℂ | w.re=x}) := by
  intro u hu v hv a b ha hb hab
  have hur : u.re=x := hu.2
  have hvr : v.re=x := hv.2
  have hre : (a • u+b • v).re=x := by
    simp only [Complex.add_re,Complex.smul_re,hur,hvr,smul_eq_mul]
    rw [←add_mul,hab,one_mul]
  have huim := (D.boundary_subset_closedQuadrant hu.1).2
  have hvim := (D.boundary_subset_closedQuadrant hv.1).2
  have hnonneg : 0≤(a • u+b • v).im := by
    simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha huim) (mul_nonneg hb hvim)
  refine ⟨?_,hre⟩
  by_cases huv : u.im≤v.im
  · apply D.mem_boundary_vertical hv.1 (hre.trans hv.2.symm) hnonneg
    simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
    calc
      a*u.im+b*v.im≤a*v.im+b*v.im := add_le_add
        (mul_le_mul_of_nonneg_left huv ha) le_rfl
      _=v.im := by rw [←add_mul,hab,one_mul]
  · apply D.mem_boundary_vertical hu.1 (hre.trans hu.2.symm) hnonneg
    simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
    calc
      a*u.im+b*v.im≤a*u.im+b*u.im := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (le_of_not_ge huv) hb)
      _=u.im := by rw [←add_mul,hab,one_mul]

theorem exists_upper_boundary_vertical_neighborhood {z : ℂ}
    (hz : z∈D.boundary) (hzi : 0<z.im) :
    ∃ O : Set ℂ, IsOpen O ∧ z∈O ∧ ∀ w∈D.boundary∩O, w.re=z.re := by
  let zu : Upper := ⟨z,hzi⟩
  have hN := D.locallyFinite_upperSlit.iInter_compl_mem_nhds D.isClosed_upperSlit zu
  obtain ⟨S,hSN,hSo,hzS⟩ := _root_.mem_nhds_iff.mp hN
  have hUpper : IsOpen {w : ℂ | 0<w.im} := isOpen_lt continuous_const Complex.continuous_im
  let O : Set ℂ := Subtype.val '' S
  have hO : IsOpen O := hUpper.isOpenMap_subtypeVal S hSo
  have hzO : z∈O := ⟨zu,hzS,rfl⟩
  have hslit (w : ℂ) (hw : w∈O) (j : J) (hwj : w.re=D.position j ∧ w.im≤D.height j) :
      z.re=D.position j := by
    obtain ⟨wu,hwu,rfl⟩ := hw
    by_contra hn
    have hnot : zu∉D.upperSlit j := fun hj => hn hj.1
    have hav := mem_iInter.mp (mem_iInter.mp (hSN hwu) j) hnot
    exact hav hwj
  by_cases hzr : z.re=0
  · refine ⟨O,hO,hzO,?_⟩
    intro w hw
    rcases hw.1 with (hwr | hwr) | hwr
    · obtain ⟨wu,hwu,heq⟩ := hw.2
      have hpos : 0<w.im := by rw [←heq];exact wu.property
      exact False.elim (hpos.ne' hwr.2)
    · exact hwr.1.trans hzr.symm
    · obtain ⟨hwi,j,hwr,hwh⟩ := hwr
      have he := hslit w hw.2 j ⟨hwr,hwh⟩
      exact False.elim ((D.position_pos j).ne (hzr.symm.trans he))
  · have hzrpos : 0<z.re := lt_of_le_of_ne (D.boundary_subset_closedQuadrant hz).1
      (Ne.symm hzr)
    refine ⟨O∩{w : ℂ | 0<w.re},hO.inter (isOpen_lt continuous_const Complex.continuous_re),
      ⟨hzO,hzrpos⟩,?_⟩
    intro w hw
    rcases hw.1 with (hwr | hwr) | hwr
    · obtain ⟨wu,hwu,heq⟩ := hw.2.1
      have hpos : 0<w.im := by rw [←heq];exact wu.property
      exact False.elim (hpos.ne' hwr.2)
    · exact False.elim ((lt_irrefl (0:ℝ)) (hwr.1 ▸ hw.2.2))
    · obtain ⟨hwi,j,hwr,hwh⟩ := hwr
      exact hwr.trans (hslit w hw.2.1 j ⟨hwr,hwh⟩).symm

theorem exists_upper_boundary_convex_ball {z : ℂ} (hz : z∈D.boundary) (hzi : 0<z.im) :
    ∃ ε : ℝ, 0<ε ∧ ∀ r : ℝ, 0<r → r≤ε → Convex ℝ (D.boundary∩ball z r) := by
  obtain ⟨O,hO,hzO,hvertical⟩ := D.exists_upper_boundary_vertical_neighborhood hz hzi
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hO z hzO
  refine ⟨ε,hε,?_⟩
  intro r hr hrε u hu v hv a b ha hb hab
  have hul : u.re=z.re := hvertical u ⟨hu.1,hball (ball_subset_ball hrε hu.2)⟩
  have hvl : v.re=z.re := hvertical v ⟨hv.1,hball (ball_subset_ball hrε hv.2)⟩
  exact ⟨((D.convex_boundary_vertical_slice z.re) ⟨hu.1,hul⟩ ⟨hv.1,hvl⟩ ha hb hab).1,
    (convex_ball z r) hu.2 hv.2 ha hb hab⟩

theorem exists_small_pathConnected_boundary_ball {z : ℂ} (hz : z∈D.boundary)
    {r : ℝ} (hr : 0<r) :
    ∃ δ : ℝ, 0<δ ∧ δ≤r ∧ IsPathConnected (D.boundary∩ball z δ) := by
  have hzq := D.boundary_subset_closedQuadrant hz
  by_cases hzi : z.im=0
  · have hzreal : (z.re:ℂ)=z := Complex.ext rfl (by simpa using hzi.symm)
    refine ⟨r,hr,le_rfl,?_⟩
    rw [←hzreal]
    exact D.isPathConnected_boundary_ball_real_center hzq.1 hr
  · obtain ⟨ε,hε,hconv⟩ := D.exists_upper_boundary_convex_ball hz
      (lt_of_le_of_ne hzq.2 (Ne.symm hzi))
    let δ := min r ε
    have hδ : 0<δ := lt_min hr hε
    refine ⟨δ,hδ,min_le_left _ _,(hconv δ hδ (min_le_right _ _)).isPathConnected ?_⟩
    exact ⟨z,hz,mem_ball_self hδ⟩

theorem locallyPathConnected_boundary : LocallyPathConnectedSpace D.boundary where
  path_connected_basis z := by
    rw [hasBasis_self]
    intro S hS
    obtain ⟨r,hr,hRS⟩ := Metric.mem_nhds_iff.mp hS
    obtain ⟨δ,hδ,hδr,hP⟩ := D.exists_small_pathConnected_boundary_ball z.property hr
    have hP' : IsPathConnected (ball z δ) := by
      have hp := hP.preimage_coe Set.inter_subset_left
      have heq : ((↑) : D.boundary→ℂ) ⁻¹' (D.boundary∩ball (z:ℂ) δ)=ball z δ := by
        ext w
        change (w.val∈D.boundary ∧ dist w.val z.val<δ) ↔ dist w z<δ
        simp only [w.property,true_and]
        rfl
      rwa [heq] at hp
    exact ⟨ball z δ,ball_mem_nhds z hδ,hP',(ball_subset_ball hδr).trans hRS⟩

#print axioms convex_boundary_vertical_slice
#print axioms exists_upper_boundary_vertical_neighborhood
#print axioms exists_upper_boundary_convex_ball
#print axioms exists_small_pathConnected_boundary_ball
#print axioms locallyPathConnected_boundary

end Cantor.InverseSpectral.Comb.Data
