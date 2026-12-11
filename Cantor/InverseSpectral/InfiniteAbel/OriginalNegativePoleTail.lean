module

public import Cantor.InverseSpectral.InfiniteAbel.NegativePoleHarnack
public import Cantor.InverseSpectral.InfiniteAbel.PhysicalGreenConvergence
public import Cantor.InverseSpectral.InfiniteAbel.KelvinGreenNormalization

/-! # Actual whole-plane decay for every negative original Green pole

Fixed-disc Harnack compares the two genuine bounded-domain Green kernels
uniformly in the cutoff radius. Their independently proved actual limits
give the original-kernel comparison. The proved negative-one decay then
gives decay for every negative real pole, without a new tail assumption.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory TopologicalSpace
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem exists_original_negative_pole_tail_comparison {p : ℝ} (hp : p<0) :
    ∃ C : ℝ,0≤C ∧ ∀ z : ℂ,2-p≤‖z‖ →
      originalDenjoyGreen D p z≤C*originalDenjoyGreen D (-1) z := by
  obtain ⟨C,hC,hComp⟩ := exists_negative_pole_green_comparison hp
  have hpΩ : (p : ℂ)∈(realCarrier E)ᶜ := fun h=>not_lt_of_ge (hmin.2 h.2) hp
  have hmΩ : ((-1 : ℝ) : ℂ)∈(realCarrier E)ᶜ := by
    intro h
    have h0 := hmin.2 h.2
    norm_num at h0
  have hden0 : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using hden 0 hmin.1 1 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro z hzfar
  by_cases hzE : z∈realCarrier E
  · rw [originalDenjoyGreen_zero_on_original enum D labels ha hb hmin p hzE]
    exact mul_nonneg hC (originalDenjoyGreen_nonneg enum D labels ha hb hE hmin hk hden0 (-1) z)
  have hzp : z≠(p : ℂ) := by
    intro heq
    rw [heq,Complex.norm_real,Real.norm_of_nonpos hp.le] at hzfar
    linarith
  have hzm : z≠((-1 : ℝ) : ℂ) := by
    intro heq
    have hnorm : ‖z‖=1 := by rw [heq];norm_num
    rw [hnorm] at hzfar
    linarith
  have hzn : z∉negativePoleDisc p := fun h=>not_lt_of_ge hzfar (negativePoleDisc_subset hp h).2
  have hl := tendsto_physicalCutoffGreen enum D labels ha hb hE hmin hU hk hk1 hden hpΩ hzE hzp
  have hr := (tendsto_physicalCutoffGreen enum D labels ha hb hE hmin hU hk hk1 hden hmΩ hzE hzm).const_mul C
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [tendsto_physicalCutoffRadius.eventually_gt_atTop (max (2-p) ‖z‖)] with n hn
  have hDisc : negativePoleDisc p⊆physicalCutoffDomain E hE n := by
    intro w hw
    have hwB := negativePoleDisc_subset hp hw
    refine ⟨?_,?_⟩
    · simpa only [mem_ball,dist_zero_right] using hwB.2.trans ((le_max_left _ _).trans_lt hn)
    · intro hwE
      exact not_lt_of_ge (hmin.2 hwE.2) hwB.1
  have hzN : z∈physicalCutoffDomain E hE n :=
    ⟨by simpa only [mem_ball,dist_zero_right] using (le_max_right _ _).trans_lt hn,hzE⟩
  simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hComp (physicalCutoffDomain E hE n) (isBounded_ball.subset sdiff_subset)
    (physicalDenjoyDomain_barriers enum D labels ha hb hE hmin hU hk hk1 hden 0 _) hDisc z hzN hzn

theorem tendsto_originalGreen_negative_pole_cobounded {p : ℝ} (hp : p<0) :
    Tendsto (originalDenjoyGreen D p) (cobounded ℂ) (𝓝 0) := by
  obtain ⟨C,hC,hBound⟩ := exists_original_negative_pole_tail_comparison enum D labels ha hb hE hmin hU hk hk1 hden hp
  have hden0 : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using hden 0 hmin.1 1 (by norm_num)
  have ht : Tendsto (fun z=>C*originalDenjoyGreen D (-1) z) (cobounded ℂ) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_originalGreen_negative_one_cobounded enum D labels ha hb hE hmin hU hk hk1 hden).const_mul C
  apply tendsto_order.mpr
  constructor
  · intro a ha0
    exact Eventually.of_forall (fun z=>ha0.trans_le (originalDenjoyGreen_nonneg enum D labels ha hb hE hmin hk hden0 p z))
  · intro b hb0
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (2-p),(tendsto_order.mp ht).2 b hb0] with z hz hzb
    exact (hBound z hz).trans_lt hzb

#print axioms exists_original_negative_pole_tail_comparison
#print axioms tendsto_originalGreen_negative_pole_cobounded

end Cantor.InverseSpectral.InfiniteAbel
