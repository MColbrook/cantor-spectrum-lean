module

public import Cantor.Operators.FiniteDenjoyGreenHarmonic

/-! # Actual arbitrary-radius Green exhaustion and reciprocity of its limit

The radii used in the definition depend on the pole, so symmetry is
proved using cofinality of actual bounded truncations, rather than an
incorrect termwise identification of two different sequences.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open Cantor.Operators
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem boundedGreen_le_finiteDenjoyGreen {p R : ℝ} (hp : (p:ℂ)∈D.unboundedDenjoyDomain)
    (hpR : (p:ℂ)∈D.boundedDenjoyDomain R) {z : ℂ}
    (hzR : z∈D.boundedDenjoyDomain R) (hzp : z≠(p:ℂ)) :
    perronGreen (D.boundedDenjoyDomain R) (p:ℂ) z≤D.finiteDenjoyGreen p z := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_gt R
  have hrad : R≤denjoyGreenRadius p n := by
    dsimp [denjoyGreenRadius]
    linarith [norm_nonneg (p:ℂ)]
  have hsub : D.boundedDenjoyDomain R⊆D.boundedDenjoyDomain (denjoyGreenRadius p n) :=
    fun w hw=>⟨ball_subset_ball hrad hw.1,hw.2⟩
  calc
    _ ≤ perronGreen (D.boundedDenjoyDomain (denjoyGreenRadius p n)) (p:ℂ) z :=
      perronGreen_mono (D.isOpen_boundedDenjoyDomain _) (D.isBounded_boundedDenjoyDomain _)
        (D.isOpen_boundedDenjoyDomain _) (D.isBounded_boundedDenjoyDomain _) hsub
        (D.boundedDenjoyDomain_barriers _) hpR (subset_closure hzR)
    _ = D.denjoyGreenStage p n z := by
      symm
      exact if_pos (show z∈D.boundedDenjoyDomain (denjoyGreenRadius p n) ∧ z≠(p:ℂ)
        from ⟨hsub hzR,hzp⟩)
    _ ≤ _ := le_ciSup (D.bddAbove_denjoyGreenStages hp z) n

theorem finiteDenjoyGreen_symm {p q : ℝ}
    (hp : (p:ℂ)∈D.unboundedDenjoyDomain) (hq : (q:ℂ)∈D.unboundedDenjoyDomain) :
    D.finiteDenjoyGreen p (q:ℂ)=D.finiteDenjoyGreen q (p:ℂ) := by
  classical
  suffices h : ∀p q : ℝ,(p:ℂ)∈D.unboundedDenjoyDomain→(q:ℂ)∈D.unboundedDenjoyDomain→
      D.finiteDenjoyGreen p (q:ℂ)≤D.finiteDenjoyGreen q (p:ℂ) from
    le_antisymm (h p q hp hq) (h q p hq hp)
  intro p q hp hq
  apply ciSup_le
  intro n
  by_cases hz : (q:ℂ)∈D.boundedDenjoyDomain (denjoyGreenRadius p n) ∧ (q:ℂ)≠(p:ℂ)
  · rw [denjoyGreenStage,if_pos hz]
    have hsym := perronGreen_symm (Ω:=⟨_,D.isOpen_boundedDenjoyDomain _⟩)
      (D.isBounded_boundedDenjoyDomain _) (D.boundedDenjoyDomain_barriers _)
      (D.real_pole_mem_boundedDenjoy hp n) hz.1
    exact hsym.trans_le (D.boundedGreen_le_finiteDenjoyGreen hq hz.1
      (D.real_pole_mem_boundedDenjoy hp n) hz.2.symm)
  · rw [denjoyGreenStage,if_neg hz]
    exact D.finiteDenjoyGreen_nonneg hq _

theorem tendsto_boundedDenjoyGreen_atTop {p : ℝ} (hp : (p:ℂ)∈D.unboundedDenjoyDomain)
    {z : ℂ} (hz : z∈D.unboundedDenjoyDomain) (hzp : z≠(p:ℂ)) :
    Tendsto (fun R : ℝ=>perronGreen (D.boundedDenjoyDomain R) (p:ℂ) z)
      atTop (𝓝 (D.finiteDenjoyGreen p z)) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  obtain ⟨n0,hn0⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (D.tendsto_denjoyGreenStages hp z) epsilon hepsilon)
  obtain ⟨n1,hn1⟩ := exists_nat_gt ‖z‖
  let n := max n0 n1
  have hzN : z∈D.boundedDenjoyDomain (denjoyGreenRadius p n) := by
    refine ⟨?_,hz⟩
    rw [mem_ball,dist_zero_right]
    have hncast : (n1:ℝ)≤n := by exact_mod_cast le_max_right n0 n1
    dsimp [denjoyGreenRadius]
    linarith [norm_nonneg (p:ℂ)]
  have hstage : D.denjoyGreenStage p n z=
      perronGreen (D.boundedDenjoyDomain (denjoyGreenRadius p n)) (p:ℂ) z :=
    if_pos ⟨hzN,hzp⟩
  have hstagele : D.denjoyGreenStage p n z≤D.finiteDenjoyGreen p z :=
    le_ciSup (D.bddAbove_denjoyGreenStages hp z) n
  have happ : D.finiteDenjoyGreen p z-D.denjoyGreenStage p n z<epsilon := by
    simpa only [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hstagele),neg_sub] using
      hn0 n (le_max_left n0 n1)
  filter_upwards [eventually_ge_atTop (denjoyGreenRadius p n)] with R hR
  have hsub : D.boundedDenjoyDomain (denjoyGreenRadius p n)⊆D.boundedDenjoyDomain R :=
    fun w hw=>⟨ball_subset_ball hR hw.1,hw.2⟩
  have hhi := D.boundedGreen_le_finiteDenjoyGreen hp (hsub (D.real_pole_mem_boundedDenjoy hp n))
    (hsub hzN) hzp
  have hlo : D.denjoyGreenStage p n z≤perronGreen (D.boundedDenjoyDomain R) (p:ℂ) z := by
    rw [hstage]
    exact perronGreen_mono (D.isOpen_boundedDenjoyDomain _) (D.isBounded_boundedDenjoyDomain _)
      (D.isOpen_boundedDenjoyDomain _) (D.isBounded_boundedDenjoyDomain _) hsub
      (D.boundedDenjoyDomain_barriers _) (D.real_pole_mem_boundedDenjoy hp n) (subset_closure hzN)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hhi),neg_sub]
  linarith

#print axioms boundedGreen_le_finiteDenjoyGreen
#print axioms finiteDenjoyGreen_symm
#print axioms tendsto_boundedDenjoyGreen_atTop

end Cantor.InverseSpectral.Realization.FiniteGapData
