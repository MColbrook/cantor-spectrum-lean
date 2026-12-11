module

public import TauCeti.Analysis.PDE.Perron.Barrier

/-! # Actual Perron solutions respect finite boundary-allocation budgets

This is a maximum-principle proof for the canonical Perron construction,
not an assumption that an abstract measure represents the Dirichlet
problem. Actual barriers on the bounded domain are explicit hypotheses
of this auxiliary and must be proved when it is applied to a domain.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology
open scoped Topology BigOperators

theorem perron_finset_sum_add_le {J : Type*} (S : Finset J) {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hbounded : IsBounded Ω)
    (hreg : ∀ξ∈frontier Ω,∃w,IsBarrier Ω ξ w)
    (g : J→ℂ→ℝ) (hg : ∀j∈S,BddBelow (g j '' frontier Ω))
    (b : ℂ→ℝ) (hbh : HarmonicOnNhd b Ω) (hbc : ContinuousOn b (closure Ω))
    {L : ℝ} (hbudget : ∀z∈frontier Ω,b z+∑j∈S,g j z≤L)
    {p : ℂ} (hp : p∈closure Ω) :
    b p+∑j∈S,perronSolution Ω (g j) p≤L := by
  classical
  induction S using Finset.induction_on generalizing b with
  | empty =>
    simp only [Finset.sum_empty,add_zero] at hbudget ⊢
    exact hbh.subharmonicOn.le_of_le_frontier hΩ hbounded hbc (harmonicOnNhd_const L)
      continuousOn_const hbudget p hp
  | @insert j S hj ih =>
    have hgj : (perronFamily Ω (g j)).Nonempty := perronFamily_nonempty (hg j (by simp))
    have hbound : perronSolution Ω (g j) p≤L-b p-∑k∈S,perronSolution Ω (g k) p := by
      apply perronSolution_le_of_forall_le hgj
      intro v hv
      rw [mem_perronFamily] at hv
      obtain ⟨H,hH,hHc,hHv⟩ := exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier
        hΩ hbounded hreg (hv.2.1.mono frontier_subset_closure)
      have hvH : v p≤H p := hv.1.le_of_le_frontier hΩ hbounded hv.2.1 hH hHc
        (fun z hz=>(hHv hz).ge) p hp
      have hbudget' : ∀z∈frontier Ω,(b+H) z+∑k∈S,g k z≤L := by
        intro z hz
        have hsum := hbudget z hz
        rw [Finset.sum_insert hj] at hsum
        have hHle : H z≤g j z := (hHv hz).le.trans (hv.2.2 z hz)
        simp only [Pi.add_apply]
        linarith
      have htotal := ih (fun k hk=>hg k (Finset.mem_insert_of_mem hk))
        (b+H) (hbh.add hH) (hbc.add hHc) hbudget'
      simp only [Pi.add_apply] at htotal
      linarith
    rw [Finset.sum_insert hj]
    linarith

theorem perron_indicator_budget {J : Type*} [Fintype J] {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hbounded : IsBounded Ω)
    (hreg : ∀ξ∈frontier Ω,∃w,IsBarrier Ω ξ w)
    (A : J→Set ℂ) {L : ℝ}
    (hbudget : ∀z∈frontier Ω,(∑j,(A j).indicator (fun _=>(1:ℝ)) z)≤L)
    {p : ℂ} (hp : p∈closure Ω) :
    (∑j,perronSolution Ω ((A j).indicator (fun _=>(1:ℝ))) p)≤L := by
  have hg (j : J) : BddBelow (((A j).indicator (fun _=>(1:ℝ))) '' frontier Ω) := by
    refine ⟨0,?_⟩
    rintro y ⟨z,hz,rfl⟩
    exact Set.indicator_nonneg (fun _ _=>zero_le_one) z
  simpa only [Pi.zero_apply,zero_add] using perron_finset_sum_add_le Finset.univ hΩ hbounded hreg
    (fun j=>(A j).indicator (fun _=>(1:ℝ))) (fun j _=>hg j)
    (fun _=>0) (harmonicOnNhd_const 0) continuousOn_const (by simpa only [zero_add] using hbudget) hp

#print axioms perron_finset_sum_add_le
#print axioms perron_indicator_budget

end Cantor.InverseSpectral.HomogeneousPW
