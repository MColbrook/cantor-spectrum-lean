module

public import Cantor.InverseSpectral.InfiniteAbel.CompactDirichletStages
public import Cantor.InverseSpectral.HomogeneousPW.HarmonicExhaustion

/-! # The actual monotone bounded harmonic Dirichlet exhaustion

Comparison on each genuine smaller domain proves stage monotonicity;
the common bound gives the actual supremum and pointwise convergence.
Each small ball off the compact carrier eventually lies in every stage
domain. Canonical local Harnack exhaustion therefore proves harmonicity
of the constructed supremum, with no supplied harmonic-limit field.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

def compactDirichletLimit (E : Set ℝ) (g : ℂ → ℝ) (z : ℂ) : ℝ :=
  ⨆ n, compactDirichletStage E g n z

theorem monotone_compactDirichletRadius : Monotone compactDirichletRadius := by
  intro n m hnm
  change (n : ℝ)+3 ≤ (m : ℝ)+3
  exact add_le_add (show (n : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr hnm) le_rfl

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
  {g : ℂ → ℝ} (hg : Continuous g) (hgout : ∀ z : ℂ, 2 ≤ ‖z‖ → g z = 0)
  {M : ℝ} (hg0 : ∀ z, 0 ≤ g z) (hgM : ∀ z, g z ≤ M)

include ha hb hE hmin hU hk hk1 hden hg hgout hg0 hgM

theorem monotone_compactDirichletStage (z : ℂ) : Monotone (fun n => compactDirichletStage E g n z) := by
  intro n m hnm
  change compactDirichletStage E g n z ≤ compactDirichletStage E g m z
  by_cases hz : z ∈ ball (0 : ℂ) (compactDirichletRadius n)
  · have ho : IsOpen (boundedCompactDenjoyDomain E (compactDirichletRadius n)) :=
      isOpen_ball.sdiff (isClosed_realCarrier (isClosed_compactSpectrum hE hmin))
    have hsub : boundedCompactDenjoyDomain E (compactDirichletRadius n) ⊆
        boundedCompactDenjoyDomain E (compactDirichletRadius m) :=
      fun w hw => ⟨ball_subset_ball (monotone_compactDirichletRadius hnm) hw.1, hw.2⟩
    have hnH := compactDirichletStage_harmonic enum D labels ha hb hE hmin hU hk hk1 hden hg n
    have hmH := (compactDirichletStage_harmonic enum D labels ha hb hE hmin hU hk hk1 hden hg m).mono hsub
    have hnC : ContinuousOn (compactDirichletStage E g n)
        (closure (boundedCompactDenjoyDomain E (compactDirichletRadius n))) :=
      (compactDirichletStage_continuous enum D labels ha hb hE hmin hU hk hk1 hden hg hgout n).continuousOn
    have hmC : ContinuousOn (compactDirichletStage E g m)
        (closure (boundedCompactDenjoyDomain E (compactDirichletRadius n))) :=
      (compactDirichletStage_continuous enum D labels ha hb hE hmin hU hk hk1 hden hg hgout m).continuousOn
    have hfr : ∀ w ∈ frontier (boundedCompactDenjoyDomain E (compactDirichletRadius n)),
        compactDirichletStage E g n w ≤ compactDirichletStage E g m w := by
      intro w hw
      by_cases hwball : w ∈ ball (0 : ℂ) (compactDirichletRadius n)
      · have hwK : w ∈ realCarrier (compactSpectrum E) := by
          by_contra hbad
          exact (ho.frontier_eq.subset hw).2 ⟨hwball, hbad⟩
        rw [compactDirichletStage_carrier_value enum D labels ha hb hE hmin hU hk hk1 hden hg n hwK,
          compactDirichletStage_carrier_value enum D labels ha hb hE hmin hU hk hk1 hden hg m hwK]
      · rw [compactDirichletStage_outside E g n hwball]
        exact (compactDirichletStage_bounds hE hmin hg0 hgM m w).1
    exact hnH.subharmonicOn.le_of_le_frontier ho (isBounded_ball.subset sdiff_subset) hnC hmH hmC hfr z
      (by rw [closure_boundedCompactDenjoyDomain E (compactDirichletRadius_pos n)]; exact ball_subset_closedBall hz)
  · rw [compactDirichletStage_outside E g n hz]
    exact (compactDirichletStage_bounds hE hmin hg0 hgM m z).1

omit ha hb hU hk hk1 hden hg hgout in
theorem compactDirichletLimit_bounds (z : ℂ) : 0 ≤ compactDirichletLimit E g z ∧ compactDirichletLimit E g z ≤ M := by
  have hb : BddAbove (range (fun n => compactDirichletStage E g n z)) := by
    refine ⟨M, ?_⟩
    rintro y ⟨n, rfl⟩
    exact (compactDirichletStage_bounds hE hmin hg0 hgM n z).2
  exact ⟨(compactDirichletStage_bounds hE hmin hg0 hgM 0 z).1.trans (le_ciSup hb 0),
    ciSup_le (fun n => (compactDirichletStage_bounds hE hmin hg0 hgM n z).2)⟩

theorem tendsto_compactDirichletStage (z : ℂ) :
    Tendsto (fun n => compactDirichletStage E g n z) atTop (𝓝 (compactDirichletLimit E g z)) := by
  apply tendsto_atTop_ciSup (monotone_compactDirichletStage enum D labels ha hb hE hmin hU hk hk1 hden hg hgout hg0 hgM z)
  refine ⟨M, ?_⟩
  rintro y ⟨n, rfl⟩
  exact (compactDirichletStage_bounds hE hmin hg0 hgM n z).2

theorem harmonicOnNhd_compactDirichletLimit :
    HarmonicOnNhd (compactDirichletLimit E g) (realCarrier (compactSpectrum E))ᶜ := by
  apply harmonicOnNhd_ciSup_of_monotone_exhaustion
    (fun z _ => monotone_compactDirichletStage enum D labels ha hb hE hmin hU hk hk1 hden hg hgout hg0 hgM z)
    (fun z _ => ⟨M, by rintro y ⟨n, rfl⟩; exact (compactDirichletStage_bounds hE hmin hg0 hgM n z).2⟩)
  intro z hz
  have ho : IsOpen (realCarrier (compactSpectrum E))ᶜ :=
    (isClosed_realCarrier (isClosed_compactSpectrum hE hmin)).isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho z hz
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (‖z‖+r)
  refine ⟨r, hr, hball, n₀, fun n => ?_⟩
  apply (compactDirichletStage_harmonic enum D labels ha hb hE hmin hU hk hk1 hden hg (n+n₀)).mono
  intro w hw
  refine ⟨?_, hball hw⟩
  rw [mem_ball, dist_zero_right]
  have hdist : ‖w-z‖ < r := mem_ball_iff_norm.mp hw
  have hnorm := norm_le_norm_sub_add w z
  dsimp only [compactDirichletRadius]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]

#print axioms monotone_compactDirichletRadius
#print axioms monotone_compactDirichletStage
#print axioms compactDirichletLimit_bounds
#print axioms tendsto_compactDirichletStage
#print axioms harmonicOnNhd_compactDirichletLimit

end Cantor.InverseSpectral.InfiniteAbel
