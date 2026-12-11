module

public import Cantor.InverseSpectral.InfiniteAbel.KelvinGreenBarriers
public import TauCeti.Analysis.Complex.ReImTopology
public import TauCeti.Topology.MetricSpace.Bounded

/-! # Actual bounded compact Denjoy Perron solutions

The actual domain is dense in its containing disk. The already
constructed barriers give genuine continuous Perron solutions on the
closed disk. Global bounds on the actual continuous boundary datum
give proved nonnegativity and a uniform upper bound.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

theorem closure_boundedCompactDenjoyDomain (E : Set ℝ) {R : ℝ} (hR : 0 < R) :
    closure (boundedCompactDenjoyDomain E R) = closedBall (0 : ℂ) R := by
  apply le_antisymm
  · exact (closure_mono sdiff_subset).trans closure_ball_subset_closedBall
  · have hd : ball (0 : ℂ) R ⊆ closure (boundedCompactDenjoyDomain E R) := by
      apply (Complex.dense_setOf_im_ne_zero.open_subset_closure_inter isOpen_ball).trans
      apply closure_mono
      intro z hz
      exact ⟨hz.1, fun h => hz.2 h.1⟩
    rw [← closure_ball (0 : ℂ) hR.ne']
    exact closure_minimal hd isClosed_closure

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem compactPerron_continuousOn {R : ℝ} (hR : 0 < R) {g : ℂ → ℝ} (hg : Continuous g) :
    ContinuousOn (perronSolution (boundedCompactDenjoyDomain E R) g) (closedBall (0 : ℂ) R) := by
  rw [← closure_boundedCompactDenjoyDomain E hR]
  exact continuousOn_perronSolution
    (isOpen_ball.sdiff (isClosed_realCarrier (isClosed_compactSpectrum hE hmin)))
    (isBounded_ball.subset sdiff_subset)
    (boundedCompactDenjoyDomain_barriers enum D labels ha hb hE hmin hU hk hk1 hden R) hg.continuousOn

theorem compactPerron_frontier_value (R : ℝ) {g : ℂ → ℝ} (hg : Continuous g)
    {z : ℂ} (hz : z ∈ frontier (boundedCompactDenjoyDomain E R)) :
    perronSolution (boundedCompactDenjoyDomain E R) g z = g z :=
  eqOn_frontier_perronSolution
    (isOpen_ball.sdiff (isClosed_realCarrier (isClosed_compactSpectrum hE hmin)))
    (isBounded_ball.subset sdiff_subset)
    (boundedCompactDenjoyDomain_barriers enum D labels ha hb hE hmin hU hk hk1 hden R) hg.continuousOn hz

omit ha hb hU hk hk1 hden in
theorem compactPerron_bounds {R M : ℝ} (hR : 0 < R) {g : ℂ → ℝ}
    (hg0 : ∀ z, 0 ≤ g z) (hgM : ∀ z, g z ≤ M) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    0 ≤ perronSolution (boundedCompactDenjoyDomain E R) g z ∧
      perronSolution (boundedCompactDenjoyDomain E R) g z ≤ M := by
  have ho : IsOpen (boundedCompactDenjoyDomain E R) :=
    isOpen_ball.sdiff (isClosed_realCarrier (isClosed_compactSpectrum hE hmin))
  have hb : IsBounded (boundedCompactDenjoyDomain E R) := isBounded_ball.subset sdiff_subset
  have hzero : (fun _ : ℂ => (0 : ℝ)) ∈ perronFamily (boundedCompactDenjoyDomain E R) g :=
    mem_perronFamily.mpr ⟨(harmonicOnNhd_const 0).subharmonicOn, continuousOn_const, fun z _ => hg0 z⟩
  have hgb : BddAbove (g '' frontier (boundedCompactDenjoyDomain E R)) :=
    ⟨M, forall_mem_image.mpr (fun z _ => hgM z)⟩
  have hzc : z ∈ closure (boundedCompactDenjoyDomain E R) :=
    (closure_boundedCompactDenjoyDomain E hR).symm ▸ hz
  exact ⟨le_perronSolution ho hb hgb hzero hzc,
    perronSolution_le ho hb ⟨_, hzero⟩ (fun z _ => hgM z) hzc⟩

theorem compactPerron_harmonic (R : ℝ) {g : ℂ → ℝ} (hg : Continuous g) :
    HarmonicOnNhd (perronSolution (boundedCompactDenjoyDomain E R) g) (boundedCompactDenjoyDomain E R) := by
  have ho : IsOpen (boundedCompactDenjoyDomain E R) :=
    isOpen_ball.sdiff (isClosed_realCarrier (isClosed_compactSpectrum hE hmin))
  have hb : IsBounded (boundedCompactDenjoyDomain E R) := isBounded_ball.subset sdiff_subset
  have hgb : IsBounded (g '' frontier (boundedCompactDenjoyDomain E R)) :=
    hb.isCompact_frontier.image hg |>.isBounded
  exact harmonicOnNhd_perronSolution ho hb hgb.bddAbove (perronFamily_nonempty hgb.bddBelow)

#print axioms closure_boundedCompactDenjoyDomain
#print axioms compactPerron_continuousOn
#print axioms compactPerron_frontier_value
#print axioms compactPerron_bounds
#print axioms compactPerron_harmonic

end Cantor.InverseSpectral.InfiniteAbel
