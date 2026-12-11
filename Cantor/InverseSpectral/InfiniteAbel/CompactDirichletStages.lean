module

public import Cantor.InverseSpectral.InfiniteAbel.CompactDirichletPerron
public import Mathlib.Topology.Piecewise

/-! # Actual continuous zero-extended bounded Dirichlet stages

The radii are n+3 and the continuous nonnegative datum is zero outside
the disk of radius two. Genuine Perron boundary values are therefore
zero on each outer circle. Piecewise continuity proves the actual
zero extension continuous on the whole plane, including those circles.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

def compactDirichletRadius (n : ℕ) : ℝ := (n : ℝ)+3

def compactDirichletStage (E : Set ℝ) (g : ℂ → ℝ) (n : ℕ) : ℂ → ℝ := by
  classical
  exact (ball (0 : ℂ) (compactDirichletRadius n)).piecewise
    (perronSolution (boundedCompactDenjoyDomain E (compactDirichletRadius n)) g) (fun _ => 0)

theorem compactDirichletRadius_pos (n : ℕ) : 0 < compactDirichletRadius n := by
  dsimp only [compactDirichletRadius]
  positivity

theorem compactDirichletStage_inside (E : Set ℝ) (g : ℂ → ℝ) (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (compactDirichletRadius n)) :
    compactDirichletStage E g n z = perronSolution (boundedCompactDenjoyDomain E (compactDirichletRadius n)) g z := by
  classical
  exact if_pos hz

theorem compactDirichletStage_outside (E : Set ℝ) (g : ℂ → ℝ) (n : ℕ) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) (compactDirichletRadius n)) : compactDirichletStage E g n z = 0 := by
  classical
  exact if_neg hz

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem compactDirichletStage_continuous {g : ℂ → ℝ} (hg : Continuous g)
    (hgout : ∀ z : ℂ, 2 ≤ ‖z‖ → g z = 0) (n : ℕ) : Continuous (compactDirichletStage E g n) := by
  classical
  let R := compactDirichletRadius n
  have hR : 0 < R := compactDirichletRadius_pos n
  have ho : IsOpen (boundedCompactDenjoyDomain E R) :=
    isOpen_ball.sdiff (isClosed_realCarrier (isClosed_compactSpectrum hE hmin))
  have hzero (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) :
      perronSolution (boundedCompactDenjoyDomain E R) g z = 0 := by
    have hfr : z ∈ frontier (boundedCompactDenjoyDomain E R) := by
      rw [ho.frontier_eq, closure_boundedCompactDenjoyDomain E hR]
      exact ⟨sphere_subset_closedBall hz, fun h => not_lt_of_ge (mem_sphere.mp hz).ge (mem_ball.mp h.1)⟩
    rw [compactPerron_frontier_value enum D labels ha hb hE hmin hU hk hk1 hden R hg hfr]
    apply hgout
    have hn : ‖z‖ = R := by simpa only [mem_sphere, dist_zero_right] using hz
    rw [hn]
    dsimp only [R, compactDirichletRadius]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hvc := compactPerron_continuousOn enum D labels ha hb hE hmin hU hk hk1 hden hR hg
  rw [← continuousOn_univ]
  unfold compactDirichletStage
  change ContinuousOn ((ball (0 : ℂ) R).piecewise (perronSolution (boundedCompactDenjoyDomain E R) g)
    (fun _ => 0)) univ
  apply ContinuousOn.piecewise
  · intro z hz
    exact hzero z (by simpa only [frontier_ball _ hR.ne'] using hz.2)
  · apply hvc.mono
    intro z hz
    simpa only [closure_ball (0 : ℂ) hR.ne'] using hz.2
  · exact continuousOn_const

omit ha hb hU hk hk1 hden in
theorem compactDirichletStage_bounds {g : ℂ → ℝ} {M : ℝ} (hg0 : ∀ z, 0 ≤ g z)
    (hgM : ∀ z, g z ≤ M) (n : ℕ) (z : ℂ) :
    0 ≤ compactDirichletStage E g n z ∧ compactDirichletStage E g n z ≤ M := by
  by_cases hz : z ∈ ball (0 : ℂ) (compactDirichletRadius n)
  · rw [compactDirichletStage_inside E g n hz]
    exact compactPerron_bounds hE hmin (compactDirichletRadius_pos n) hg0 hgM (ball_subset_closedBall hz)
  · rw [compactDirichletStage_outside E g n hz]
    exact ⟨le_rfl, (hg0 0).trans (hgM 0)⟩

theorem compactDirichletStage_harmonic {g : ℂ → ℝ} (hg : Continuous g) (n : ℕ) :
    HarmonicOnNhd (compactDirichletStage E g n) (boundedCompactDenjoyDomain E (compactDirichletRadius n)) := by
  have hP := compactPerron_harmonic enum D labels ha hb hE hmin hU hk hk1 hden (compactDirichletRadius n) hg
  intro z hz
  apply (harmonicAt_congr_nhds ?_).mpr (hP z hz)
  filter_upwards [isOpen_ball.mem_nhds hz.1] with w hw
  exact compactDirichletStage_inside E g n hw

theorem compactDirichletStage_carrier_value {g : ℂ → ℝ} (hg : Continuous g) (n : ℕ)
    {z : ℂ} (hz : z ∈ realCarrier (compactSpectrum E)) : compactDirichletStage E g n z = g z := by
  have hnorm : ‖z‖ ≤ 1 := by
    have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz.1])
    rw [hzr, norm_real, Real.norm_eq_abs, abs_of_nonneg (compactSpectrum_subset_unit_interval hmin hz.2).1]
    exact (compactSpectrum_subset_unit_interval hmin hz.2).2
  have hball : z ∈ ball (0 : ℂ) (compactDirichletRadius n) := by
    rw [mem_ball, dist_zero_right]
    dsimp only [compactDirichletRadius]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ho : IsOpen (boundedCompactDenjoyDomain E (compactDirichletRadius n)) :=
    isOpen_ball.sdiff (isClosed_realCarrier (isClosed_compactSpectrum hE hmin))
  have hfr : z ∈ frontier (boundedCompactDenjoyDomain E (compactDirichletRadius n)) := by
    rw [ho.frontier_eq, closure_boundedCompactDenjoyDomain E (compactDirichletRadius_pos n)]
    exact ⟨ball_subset_closedBall hball, fun h => h.2 hz⟩
  rw [compactDirichletStage_inside E g n hball]
  exact compactPerron_frontier_value enum D labels ha hb hE hmin hU hk hk1 hden _ hg hfr

#print axioms compactDirichletRadius_pos
#print axioms compactDirichletStage_inside
#print axioms compactDirichletStage_outside
#print axioms compactDirichletStage_continuous
#print axioms compactDirichletStage_bounds
#print axioms compactDirichletStage_harmonic
#print axioms compactDirichletStage_carrier_value

end Cantor.InverseSpectral.InfiniteAbel
