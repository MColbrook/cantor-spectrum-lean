module

public import Cantor.Operators.GreenCrossEvaluation

/-! # Symmetry of the actual bounded regular-domain Perron Green function

The proof constructs disjoint smooth pole cutoffs, proves their genuine
H¹₀ Dirichlet reciprocity, and evaluates both sides by the actual planar
fundamental solution. No Green symmetry or weak-solution oracle is assumed.
The open domain may have slit boundaries; regularity is the actual existence
of a Perron barrier at each boundary point.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Topology ContDiff Gradient Laplacian Distributions

theorem exists_disjoint_pole_bumps {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {p q : ℂ} (hp : p∈Ω) (hq : q∈Ω) (hpq : p≠q) :
    ∃B : ContDiffBump p,∃C : ContDiffBump q,
      tsupport (B : ℂ→ℝ)⊆Ω ∧ tsupport (C : ℂ→ℝ)⊆Ω ∧
      Disjoint (tsupport (B : ℂ→ℝ)) (tsupport (C : ℂ→ℝ)) := by
  obtain ⟨rp,hrp,hpball⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hp)
  obtain ⟨rq,hrq,hqball⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hq)
  have hd : 0<dist p q := dist_pos.mpr hpq
  let a := min (min rp rq) (dist p q/3)
  have ha : 0<a := lt_min (lt_min hrp hrq) (by positivity)
  have hap : a≤rp := (min_le_left _ _).trans (min_le_left _ _)
  have haq : a≤rq := (min_le_left _ _).trans (min_le_right _ _)
  have had : a≤dist p q/3 := min_le_right _ _
  let B : ContDiffBump p := ⟨a/4,a/2,by positivity,by linarith⟩
  let C : ContDiffBump q := ⟨a/4,a/2,by positivity,by linarith⟩
  refine ⟨B,C,?_,?_,?_⟩
  · rw [B.tsupport_eq]
    intro z hz
    apply hpball
    apply lt_of_le_of_lt (mem_closedBall.mp hz)
    change a/2<rp
    linarith
  · rw [C.tsupport_eq]
    intro z hz
    apply hqball
    apply lt_of_le_of_lt (mem_closedBall.mp hz)
    change a/2<rq
    linarith
  · rw [B.tsupport_eq,C.tsupport_eq]
    apply closedBall_disjoint_closedBall
    change a/2+a/2<dist p q
    linarith

theorem regularizedGreen_eq_green_of_other_cutoff {Ω : Set ℂ} {p q : ℂ}
    (B : ContDiffBump p) (C : ContDiffBump q)
    (hBC : Disjoint (tsupport (B : ℂ→ℝ)) (tsupport (C : ℂ→ℝ))) :
    regularizedGreen Ω p B q=perronGreen Ω p q := by
  have hqC : q∈tsupport (C : ℂ→ℝ) := by
    apply subset_tsupport
    change C q≠0
    rw [C.one_of_mem_closedBall (mem_closedBall_self C.rIn_pos.le)]
    norm_num
  have hqB : q∉tsupport (B : ℂ→ℝ) := fun h=>Set.disjoint_left.mp hBC h hqC
  rw [regularizedGreen_eq_green_add,image_eq_zero_of_notMem_tsupport hqB,zero_mul,add_zero]

/-- Actual Green reciprocity on every bounded regular planar open domain.
No connectedness, smooth boundary, prescribed Green kernel, or variational
representation is supplied. -/
theorem perronGreen_symm {Ω : Opens ℂ} (hb : IsBounded (Ω : Set ℂ))
    (hreg : ∀ξ∈frontier (Ω : Set ℂ),∃w : ℂ→ℝ,IsBarrier (Ω : Set ℂ) ξ w)
    {p q : ℂ} (hp : p∈Ω) (hq : q∈Ω) :
    perronGreen Ω p q=perronGreen Ω q p := by
  by_cases hpq : p=q
  · subst q
    rfl
  obtain ⟨B,C,hB,hC,hBC⟩ := exists_disjoint_pole_bumps Ω.isOpen hp hq hpq
  have hrec := regularizedGreen_dirichlet_reciprocity hb hreg hp hq B hB C hC
  rw [regularizedGreen_cross_integral hb hp hq B hB C hC hBC,
    regularizedGreen_cross_integral hb hq hp C hC B hB hBC.symm,
    regularizedGreen_eq_green_of_other_cutoff B C hBC,
    regularizedGreen_eq_green_of_other_cutoff C B hBC.symm] at hrec
  nlinarith [Real.pi_pos]

#print axioms exists_disjoint_pole_bumps
#print axioms regularizedGreen_eq_green_of_other_cutoff
#print axioms perronGreen_symm

end Cantor.Operators
