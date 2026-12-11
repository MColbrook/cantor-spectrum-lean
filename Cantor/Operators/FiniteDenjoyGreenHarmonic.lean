module

public import Cantor.Operators.FiniteDenjoyGreenExhaustion

/-! # Genuine harmonicity and convergence of the unbounded Green exhaustion

On each sufficiently small actual ball away from the pole, a tail of the
stages is harmonic. The canonical monotone Harnack theorem is applied by
the independently developed local-exhaustion adapter. Initial clipped
stages are not assumed harmonic at their artificial circles.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open Cantor.Operators Cantor.InverseSpectral.HomogeneousPW
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem denjoyGreenStages_locally_harmonic {p : ℝ} (hp : (p:ℂ)∈D.unboundedDenjoyDomain)
    {z : ℂ} (hz : z∈D.unboundedDenjoyDomain\{(p:ℂ)}) :
    ∃r>0,ball z r⊆D.unboundedDenjoyDomain\{(p:ℂ)} ∧
      ∃n0 : ℕ,∀n,HarmonicOnNhd (D.denjoyGreenStage p (n+n0)) (ball z r) := by
  classical
  have ho : IsOpen (D.unboundedDenjoyDomain\{(p:ℂ)}) :=
    D.isClosed_complexFiniteBands.isOpen_compl.sdiff isClosed_singleton
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho z hz
  obtain ⟨n0,hn0⟩ := exists_nat_gt (‖z‖+r)
  have hbounded : ∀n : ℕ,ball z r⊆D.boundedDenjoyDomain (denjoyGreenRadius p (n+n0)) := by
    intro n w hw
    refine ⟨?_,(hball hw).1⟩
    rw [mem_ball,dist_zero_right]
    have hdist : ‖w-z‖<r := by simpa only [dist_eq_norm] using mem_ball.mp hw
    have hnorm := norm_le_norm_sub_add w z
    dsimp [denjoyGreenRadius]
    push_cast
    linarith [norm_nonneg (p:ℂ),Nat.cast_nonneg (α := ℝ) n]
  refine ⟨r,hr,hball,n0,?_⟩
  intro n w hw
  have hG := harmonicOnNhd_perronGreen (D.isOpen_boundedDenjoyDomain _)
    (D.isBounded_boundedDenjoyDomain _) (D.real_pole_mem_boundedDenjoy hp (n+n0)) w
    ⟨hbounded n hw,(hball hw).2⟩
  apply (harmonicAt_congr_nhds ?_).mpr hG
  filter_upwards [isOpen_ball.mem_nhds hw] with v hv
  exact if_pos (show v∈D.boundedDenjoyDomain (denjoyGreenRadius p (n+n0)) ∧ v≠(p:ℂ)
    from ⟨hbounded n hv,(hball hv).2⟩)

theorem harmonicOnNhd_finiteDenjoyGreen {p : ℝ} (hp : (p:ℂ)∈D.unboundedDenjoyDomain) :
    HarmonicOnNhd (D.finiteDenjoyGreen p) (D.unboundedDenjoyDomain\{(p:ℂ)}) := by
  exact harmonicOnNhd_ciSup_of_monotone_exhaustion
    (fun z _=>D.denjoyGreenStage_mono hp z)
    (fun z _=>D.bddAbove_denjoyGreenStages hp z)
    (fun z hz=>D.denjoyGreenStages_locally_harmonic hp hz)

theorem tendsto_denjoyGreenStages {p : ℝ} (hp : (p:ℂ)∈D.unboundedDenjoyDomain) (z : ℂ) :
    Tendsto (fun n=>D.denjoyGreenStage p n z) atTop (𝓝 (D.finiteDenjoyGreen p z)) :=
  tendsto_atTop_ciSup (D.denjoyGreenStage_mono hp z) (D.bddAbove_denjoyGreenStages hp z)

#print axioms denjoyGreenStages_locally_harmonic
#print axioms harmonicOnNhd_finiteDenjoyGreen
#print axioms tendsto_denjoyGreenStages

end Cantor.InverseSpectral.Realization.FiniteGapData
