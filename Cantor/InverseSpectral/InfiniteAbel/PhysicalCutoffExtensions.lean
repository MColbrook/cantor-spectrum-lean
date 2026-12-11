module

public import Cantor.InverseSpectral.InfiniteAbel.PhysicalDenjoyBarriers
public import Cantor.InverseSpectral.DirectCauchy.GreenCutoffFormula

/-! # Actual bounded-radius physical cutoff extensions and Green formula

For every radius n+1 the constructed original-domain barriers discharge
the canonical Dirichlet theorem. The actual harmonic extensions satisfy
the proved Green source formula, including nonzero carrier boundary data.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory TopologicalSpace
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal ContDiff Laplacian

def physicalCutoffRadius (n : ℕ) : ℝ := (n : ℝ)+1

def physicalCutoffDomain (E : Set ℝ) (hE : IsClosed E) (n : ℕ) : Opens ℂ :=
  ⟨ball 0 (physicalCutoffRadius n) \ realCarrier E, isOpen_ball.sdiff (isClosed_realCarrier hE)⟩

theorem tendsto_physicalCutoffRadius : Tendsto physicalCutoffRadius atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro B
  filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually_ge_atTop B]
    with n hn
  change B ≤ (n : ℝ)+1
  linarith

theorem frontier_physicalCutoffDomain {E : Set ℝ} (hE : IsClosed E) (n : ℕ) {z : ℂ}
    (hz : z ∈ frontier (physicalCutoffDomain E hE n : Set ℂ)) :
    z ∈ realCarrier E ∨ ‖z‖ = physicalCutoffRadius n := by
  by_cases hzE : z ∈ realCarrier E
  · exact Or.inl hzE
  · right
    have hcl := (physicalCutoffDomain E hE n).isOpen.frontier_eq.subset hz |>.1
    have hnorm : ‖z‖ ≤ physicalCutoffRadius n := by
      have h := (closure_mono (show (physicalCutoffDomain E hE n : Set ℂ) ⊆ ball 0 (physicalCutoffRadius n) from sdiff_subset)).trans
        closure_ball_subset_closedBall hcl
      simpa only [mem_closedBall, dist_zero_right] using h
    have hn : physicalCutoffRadius n ≤ ‖z‖ := by
      by_contra h
      apply ((physicalCutoffDomain E hE n).isOpen.frontier_eq.subset hz).2
      exact ⟨by simpa only [mem_ball, dist_zero_right] using lt_of_not_ge h, hzE⟩
    exact le_antisymm hnorm hn

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
  (chi : ℂ → ℝ) (hchi : ContDiff ℝ ∞ chi)

def physicalCutoffExtension (n : ℕ) : ℂ → ℝ :=
  Classical.choose (exists_harmonic_extension_green_cutoff_formula
    (Ω := physicalCutoffDomain E hE n) (isBounded_ball.subset sdiff_subset)
    (physicalDenjoyDomain_barriers enum D labels ha hb hE hmin hU hk hk1 hden 0 (physicalCutoffRadius n)) hchi)

theorem physicalCutoffExtension_spec (n : ℕ) :
    HarmonicOnNhd (physicalCutoffExtension enum D labels ha hb hE hmin hU hk hk1 hden chi hchi n)
      (physicalCutoffDomain E hE n) ∧
    ContinuousOn (physicalCutoffExtension enum D labels ha hb hE hmin hU hk hk1 hden chi hchi n)
      (closure (physicalCutoffDomain E hE n : Set ℂ)) ∧
    EqOn (physicalCutoffExtension enum D labels ha hb hE hmin hU hk hk1 hden chi hchi n) chi
      (frontier (physicalCutoffDomain E hE n : Set ℂ)) ∧
    ∀ p ∈ physicalCutoffDomain E hE n, (∀ᶠ z in 𝓝 p, Δ chi z = 0) →
      physicalCutoffExtension enum D labels ha hb hE hmin hU hk hk1 hden chi hchi n p =
        chi p+(1/(2*Real.pi))*(∫ z in physicalCutoffDomain E hE n,
          perronGreen (physicalCutoffDomain E hE n) p z*Δ chi z) :=
  Classical.choose_spec (exists_harmonic_extension_green_cutoff_formula
    (Ω := physicalCutoffDomain E hE n) (isBounded_ball.subset sdiff_subset)
    (physicalDenjoyDomain_barriers enum D labels ha hb hE hmin hU hk hk1 hden 0 (physicalCutoffRadius n)) hchi)

#print axioms tendsto_physicalCutoffRadius
#print axioms frontier_physicalCutoffDomain
#print axioms physicalCutoffExtension_spec

end Cantor.InverseSpectral.InfiniteAbel
