module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalRegularContinuity

/-! # Actual bounded-radius Green stages in the original infinite-gap domain

The radius is the same explicit |p|+n+1 used by the finite-prefix Green
exhaustions. Thus every genuine finite-prefix stage embeds into the
original-carrier stage with the same radius. Actual domain monotonicity
and the proved regular-part comparison give monotonicity and a pointwise
bound by the already constructed original Green kernel.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory TopologicalSpace
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.FiniteGapData Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

def originalRadiusDomain (E : Set ℝ) (hE : IsClosed E) (p : ℝ) (n : ℕ) : Opens ℂ :=
  ⟨ball 0 (denjoyGreenRadius p n) \ realCarrier E, isOpen_ball.sdiff (isClosed_realCarrier hE)⟩

def originalRadiusGreenStage (E : Set ℝ) (hE : IsClosed E) (p : ℝ) (n : ℕ) (z : ℂ) : ℝ := by
  classical
  exact if z ∈ originalRadiusDomain E hE p n ∧ z ≠ (p : ℂ)
    then perronGreen (originalRadiusDomain E hE p n) (p : ℂ) z else 0

def originalRadiusGreen (E : Set ℝ) (hE : IsClosed E) (p : ℝ) (z : ℂ) : ℝ :=
  ⨆ n, originalRadiusGreenStage E hE p n z

theorem real_pole_mem_originalRadius {E : Set ℝ} (hE : IsClosed E) {p : ℝ}
    (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) (n : ℕ) : (p : ℂ) ∈ originalRadiusDomain E hE p n := by
  refine ⟨?_, hp⟩
  rw [mem_ball, dist_zero_right]
  dsimp only [denjoyGreenRadius]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem originalRadiusGreenStage_nonneg {E : Set ℝ} (hE : IsClosed E) {p : ℝ}
    (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) (n : ℕ) (z : ℂ) :
    0 ≤ originalRadiusGreenStage E hE p n z := by
  classical
  unfold originalRadiusGreenStage
  split_ifs with hz
  · exact perronGreen_nonneg (originalRadiusDomain E hE p n).isOpen (isBounded_ball.subset sdiff_subset)
      (real_pole_mem_originalRadius hE hp n) hz.1 hz.2
  · exact le_rfl

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem originalRadiusGreenStage_le_original {p : ℝ} (hp : (p : ℂ) ∈ (realCarrier E)ᶜ)
    (n : ℕ) (z : ℂ) : originalRadiusGreenStage E hE p n z ≤ originalDenjoyGreen D p z := by
  classical
  unfold originalRadiusGreenStage
  split_ifs with hz
  · exact boundedGreen_le_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hk1 hden
      (Omega := originalRadiusDomain E hE p n)
      (isBounded_ball.subset sdiff_subset)
      (physicalDenjoyDomain_barriers enum D labels ha hb hE hmin hU hk hk1 hden 0 _)
      (fun _ hw => hw.2) (real_pole_mem_originalRadius hE hp n) hz.1 hz.2
  · have hden0 : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1) := by
      simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num)
    exact originalDenjoyGreen_nonneg enum D labels ha hb hE hmin hk hden0 p z

theorem originalRadiusGreenStages_bddAbove {p : ℝ} (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) (z : ℂ) :
    BddAbove (range (fun n => originalRadiusGreenStage E hE p n z)) := by
  refine ⟨originalDenjoyGreen D p z, ?_⟩
  rintro a ⟨n,rfl⟩
  exact originalRadiusGreenStage_le_original enum D labels ha hb hE hmin hU hk hk1 hden hp n z

theorem monotone_originalRadiusGreenStage {p : ℝ} (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) (z : ℂ) :
    Monotone (fun n => originalRadiusGreenStage E hE p n z) := by
  classical
  intro n m hnm
  have hr : denjoyGreenRadius p n ≤ denjoyGreenRadius p m := by
    dsimp only [denjoyGreenRadius]
    have hn : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
    linarith
  have hsub : (originalRadiusDomain E hE p n : Set ℂ) ⊆ originalRadiusDomain E hE p m :=
    fun _ hz => ⟨ball_subset_ball hr hz.1,hz.2⟩
  by_cases hz : z ∈ originalRadiusDomain E hE p n ∧ z ≠ (p : ℂ)
  · have hzm : z ∈ originalRadiusDomain E hE p m ∧ z ≠ (p : ℂ) := ⟨hsub hz.1,hz.2⟩
    simpa only [originalRadiusGreenStage, if_pos hz, if_pos hzm] using
      perronGreen_mono (originalRadiusDomain E hE p n).isOpen (isBounded_ball.subset sdiff_subset)
        (originalRadiusDomain E hE p m).isOpen (isBounded_ball.subset sdiff_subset) hsub
        (physicalDenjoyDomain_barriers enum D labels ha hb hE hmin hU hk hk1 hden 0 _)
        (real_pole_mem_originalRadius hE hp n) (subset_closure hz.1)
  · simpa only [originalRadiusGreenStage, if_neg hz] using originalRadiusGreenStage_nonneg hE hp m z

#print axioms real_pole_mem_originalRadius
#print axioms originalRadiusGreenStage_nonneg
#print axioms originalRadiusGreenStage_le_original
#print axioms originalRadiusGreenStages_bddAbove
#print axioms monotone_originalRadiusGreenStage

end Cantor.InverseSpectral.InfiniteAbel
