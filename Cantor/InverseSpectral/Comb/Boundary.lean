module

public import Cantor.InverseSpectral.Comb.Domain
public import Mathlib.Topology.Algebra.Module.Cardinality

/-! # The exact boundary of a countable summable-height quadrant comb

Countably many vertical slit coordinates leave a dense set of available
horizontal coordinates. Thus the closure is the entire closed quadrant;
the actual boundary consists precisely of its axes and removed slits.
No boundary extension of a conformal map is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric
open scoped Topology

variable {J : Type*} [Countable J] (D : Comb.Data J)

def closedQuadrant : Set ℂ := {z | 0≤z.re ∧ 0≤z.im}

def boundary : Set ℂ :=
  {z | 0≤z.re ∧ z.im=0} ∪ {z | z.re=0 ∧ 0≤z.im} ∪
    {z | 0<z.im ∧ ∃ j, z.re=D.position j ∧ z.im≤D.height j}

theorem isClosed_closedQuadrant : IsClosed (closedQuadrant : Set ℂ) :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le continuous_const Complex.continuous_im)

theorem mem_closure_of_mem_closedQuadrant {z : ℂ} (hz : z∈closedQuadrant) :
    z∈closure D.domain := by
  have hd : Dense (Set.range D.position)ᶜ := (Set.countable_range D.position).dense_compl ℝ
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨a,ha,hnear⟩ := hd.exists_dist_lt (z.re+ε/4) (by linarith : 0<ε/8)
  have hnear' : |a-(z.re+ε/4)|<ε/8 := by
    simpa only [Real.dist_eq,abs_sub_comm] using hnear
  have hapos : 0<a := by linarith [(abs_lt.mp hnear').1,hz.1]
  have haabs : |z.re-a|<ε/2 := by
    rw [abs_lt]
    constructor <;> linarith [(abs_lt.mp hnear').1,(abs_lt.mp hnear').2]
  let w : ℂ := ⟨a,z.im+ε/4⟩
  have hw : w∈D.domain := by
    refine ⟨hapos,by change 0<z.im+ε/4;linarith [hz.2],?_⟩
    intro j heq
    exact False.elim (ha ⟨j,heq.symm⟩)
  refine ⟨w,hw,?_⟩
  have him : |z.im-(z.im+ε/4)|=ε/4 := by
    have heq : z.im-(z.im+ε/4)= -(ε/4) := by ring
    rw [heq,abs_neg,abs_of_pos (by linarith : 0<ε/4)]
  calc
    dist z w=‖z-w‖ := dist_eq_norm _ _
    _≤|(z-w).re|+|(z-w).im| := Complex.norm_le_abs_re_add_abs_im _
    _=|z.re-a|+ε/4 := by simp only [Complex.sub_re,Complex.sub_im,w,him]
    _<ε := by linarith

theorem closure_domain : closure D.domain=closedQuadrant := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun _ hz => ⟨hz.1.le,hz.2.1.le⟩) isClosed_closedQuadrant
  · exact fun _ hz => D.mem_closure_of_mem_closedQuadrant hz

theorem frontier_domain : frontier D.domain=D.boundary := by
  rw [D.isOpen_domain.frontier_eq,D.closure_domain]
  ext z
  constructor
  · rintro ⟨hz,hnot⟩
    by_cases hre : z.re=0
    · exact Or.inl (Or.inr ⟨hre,hz.2⟩)
    by_cases him : z.im=0
    · exact Or.inl (Or.inl ⟨hz.1,him⟩)
    have hrep : 0<z.re := lt_of_le_of_ne hz.1 (Ne.symm hre)
    have himp : 0<z.im := lt_of_le_of_ne hz.2 (Ne.symm him)
    have hslit : ∃ j, z.re=D.position j ∧ z.im≤D.height j := by
      by_contra hn
      apply hnot
      refine ⟨hrep,himp,?_⟩
      intro j hj
      exact lt_of_not_ge (fun h => hn ⟨j,hj,h⟩)
    exact Or.inr ⟨himp,hslit⟩
  · intro hz
    rcases hz with (hz | hz) | hz
    · refine ⟨⟨hz.1,hz.2.symm ▸ le_rfl⟩,?_⟩
      intro hm
      exact (lt_irrefl (0:ℝ)) (hz.2 ▸ hm.2.1)
    · refine ⟨⟨hz.1.symm ▸ le_rfl,hz.2⟩,?_⟩
      intro hm
      exact (lt_irrefl (0:ℝ)) (hz.1 ▸ hm.1)
    · obtain ⟨him,j,hre,hh⟩ := hz
      refine ⟨⟨hre.symm ▸ (D.position_pos j).le,him.le⟩,?_⟩
      intro hm
      exact (hm.2.2 j hre).not_ge hh

#print axioms mem_closure_of_mem_closedQuadrant
#print axioms closure_domain
#print axioms frontier_domain

end Cantor.InverseSpectral.Comb.Data
