module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenRegularPart
public import Cantor.InverseSpectral.InfiniteAbel.PhysicalDenjoyBarriers

/-! # Global regular-part continuity and actual bounded Green comparison

The logarithmic cancellation is harmonic at its actual pole and is
continuous elsewhere by the proved original Green boundary theorem.
Consequently the regular part is continuous on the whole plane. An
ordinary bounded maximum principle compares any actual bounded-domain
Perron Green kernel to the constructed original Green kernel.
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

theorem continuous_originalGreenRegularPart {p : ℝ} (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) :
    Continuous (originalGreenRegularPart D p) := by
  have hden0 : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1) := by
    simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num)
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = (p : ℂ)
  · subst z
    exact (harmonicOnNhd_originalGreenRegularPart enum D labels ha hb hE hmin hU hk hden0 hp _ hp).1.continuousAt
  · apply (continuousAt_update_of_ne hz).mpr
    exact (continuousAt_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hk1 hden hp hz).add
      ((continuousAt_id.sub_const (p : ℂ)).norm.log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)))

theorem boundedGreen_le_originalDenjoyGreen {Omega : Opens ℂ} (hbounded : IsBounded (Omega : Set ℂ))
    (hreg : ∀ xi ∈ frontier (Omega : Set ℂ), ∃ s : ℂ → ℝ, IsBarrier (Omega : Set ℂ) xi s)
    (hsub : (Omega : Set ℂ) ⊆ (realCarrier E)ᶜ) {p : ℝ} (hp : (p : ℂ) ∈ Omega)
    {z : ℂ} (hz : z ∈ Omega) (hzp : z ≠ (p : ℂ)) :
    perronGreen Omega (p : ℂ) z ≤ originalDenjoyGreen D p z := by
  have hden0 : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1) := by
    simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num)
  have hP := harmonicOnNhd_perronPoleLog Omega.isOpen hbounded hp
  have hPC := continuousOn_perronSolution Omega.isOpen hbounded hreg
    (continuousOn_poleLog_frontier Omega.isOpen hp)
  have hR := (harmonicOnNhd_originalGreenRegularPart enum D labels ha hb hE hmin hU hk hden0 (hsub hp)).mono hsub
  have hRC : ContinuousOn (originalGreenRegularPart D p) (closure (Omega : Set ℂ)) :=
    (continuous_originalGreenRegularPart enum D labels ha hb hE hmin hU hk hk1 hden (hsub hp)).continuousOn
  have hfront : ∀ xi ∈ frontier (Omega : Set ℂ),
      perronSolution Omega (poleLog (p : ℂ)) xi ≤ originalGreenRegularPart D p xi := by
    intro xi hxi
    have hne : xi ≠ (p : ℂ) := by
      intro heq
      subst xi
      exact (Omega.isOpen.frontier_eq.subset hxi).2 hp
    rw [eqOn_frontier_perronSolution Omega.isOpen hbounded hreg
      (continuousOn_poleLog_frontier Omega.isOpen hp) hxi, originalGreenRegularPart_of_ne D p hne]
    have h0 := originalDenjoyGreen_nonneg enum D labels ha hb hE hmin hk hden0 p xi
    change Real.log ‖xi-(p : ℂ)‖ ≤ originalDenjoyGreen D p xi+Real.log ‖xi-(p : ℂ)‖
    linarith
  have hle := hP.subharmonicOn.le_of_le_frontier Omega.isOpen hbounded hPC hR hRC hfront z (subset_closure hz)
  rw [originalGreenRegularPart_of_ne D p hzp] at hle
  change perronSolution Omega (poleLog (p : ℂ)) z-Real.log ‖z-(p : ℂ)‖ ≤ _
  linarith

#print axioms continuous_originalGreenRegularPart
#print axioms boundedGreen_le_originalDenjoyGreen

end Cantor.InverseSpectral.InfiniteAbel
