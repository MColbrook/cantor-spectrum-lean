module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalRadiusGreenIdentification
public import Cantor.InverseSpectral.InfiniteAbel.PhysicalCutoffExtensions

/-! # Actual cutoff-radius Green kernels converge to the original kernel

The original pole-adapted radius exhaustion is already identified with
the actual original Green function. Every fixed adapted stage embeds
in every sufficiently large cutoff disk. The actual original kernel
bounds all admitted cutoff kernels from above. An ordinary real cofinal
squeeze proves genuine pointwise convergence away from the pole.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory TopologicalSpace
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.FiniteGapData Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem tendsto_of_cofinal_lower_bounds {f lower : ℕ → ℝ} {L : ℝ}
    (hl : Tendsto lower atTop (𝓝 L)) (hu : ∀ᶠ n in atTop, f n ≤ L)
    (hcofinal : ∀ m : ℕ, ∀ᶠ n in atTop, lower m ≤ f n) : Tendsto f atTop (𝓝 L) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨m, hm⟩ := ((tendsto_order.mp hl).1 a ha).exists
    exact (hcofinal m).mono (fun n hn => hm.trans_le hn)
  · intro a ha
    exact hu.mono (fun n hn => hn.trans_lt ha)

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem tendsto_physicalCutoffGreen {p : ℝ} (hp : (p : ℂ) ∈ (realCarrier E)ᶜ)
    {z : ℂ} (hz : z ∈ (realCarrier E)ᶜ) (hzp : z ≠ (p : ℂ)) :
    Tendsto (fun n => perronGreen (physicalCutoffDomain E hE n) (p : ℂ) z)
      atTop (𝓝 (originalDenjoyGreen D p z)) := by
  classical
  have hinside : ∀ᶠ n in atTop, (p : ℂ) ∈ physicalCutoffDomain E hE n ∧ z ∈ physicalCutoffDomain E hE n := by
    filter_upwards [tendsto_physicalCutoffRadius.eventually_gt_atTop (max ‖(p : ℂ)‖ ‖z‖)] with n hn
    exact ⟨⟨by simpa only [mem_ball, dist_zero_right] using (le_max_left _ _).trans_lt hn, hp⟩,
      ⟨by simpa only [mem_ball, dist_zero_right] using (le_max_right _ _).trans_lt hn, hz⟩⟩
  apply tendsto_of_cofinal_lower_bounds
    (tendsto_originalRadiusGreenStages enum D labels ha hb hE hmin hU hk hk1 hden hp z) ?_ ?_
  · filter_upwards [hinside] with n hn
    exact boundedGreen_le_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hk1 hden
      (Omega := physicalCutoffDomain E hE n) (isBounded_ball.subset sdiff_subset)
      (physicalDenjoyDomain_barriers enum D labels ha hb hE hmin hU hk hk1 hden 0 _)
      (fun _ hw => hw.2) hn.1 hn.2 hzp
  · intro m
    filter_upwards [hinside, tendsto_physicalCutoffRadius.eventually_ge_atTop (denjoyGreenRadius p m)] with n hn hR
    have hsub : (originalRadiusDomain E hE p m : Set ℂ) ⊆ physicalCutoffDomain E hE n :=
      fun w hw => ⟨ball_subset_ball hR hw.1,hw.2⟩
    by_cases hzold : z ∈ originalRadiusDomain E hE p m ∧ z ≠ (p : ℂ)
    · simpa only [originalRadiusGreenStage, if_pos hzold] using
        perronGreen_mono (originalRadiusDomain E hE p m).isOpen (isBounded_ball.subset sdiff_subset)
          (physicalCutoffDomain E hE n).isOpen (isBounded_ball.subset sdiff_subset) hsub
          (physicalDenjoyDomain_barriers enum D labels ha hb hE hmin hU hk hk1 hden 0 _)
          (real_pole_mem_originalRadius hE hp m) (subset_closure hzold.1)
    · simpa only [originalRadiusGreenStage, if_neg hzold] using
        perronGreen_nonneg (physicalCutoffDomain E hE n).isOpen (isBounded_ball.subset sdiff_subset) hn.1 hn.2 hzp

#print axioms tendsto_of_cofinal_lower_bounds
#print axioms tendsto_physicalCutoffGreen

end Cantor.InverseSpectral.InfiniteAbel
