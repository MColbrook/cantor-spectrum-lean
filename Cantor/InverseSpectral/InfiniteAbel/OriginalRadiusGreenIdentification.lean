module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalRadiusGreenStages

/-! # The genuine physical radius exhaustion equals the constructed original Green kernel

Every finite-prefix bounded stage lies below the original-carrier stage
of exactly the same radius. Taking both actual suprema proves one
inequality. The independently proved regular-part comparison proves the
other. Hence the actual monotone radius exhaustion converges to the
existing original Green kernel, with no supplied Green uniqueness or
exhaustion identity.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory TopologicalSpace
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.FiniteGapData Cantor.InverseSpectral.Realization.Boundary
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

theorem prefixGreenStage_le_originalRadius {p : ℝ} (hp : (p : ℂ) ∈ (realCarrier E)ᶜ)
    (N : ℕ) (hpN : (p : ℂ) ∈ (D N).unboundedDenjoyDomain) (n : ℕ) (z : ℂ) :
    (D N).denjoyGreenStage p n z ≤ originalRadiusGreenStage E hE p n z := by
  classical
  have hsub : (D N).boundedDenjoyDomain (denjoyGreenRadius p n) ⊆ originalRadiusDomain E hE p n := by
    intro w hw
    refine ⟨hw.1, fun h => hw.2 ?_⟩
    exact ⟨h.1, labeled_prefix_bands_contains_original hmin enum D labels ha hb N h.2⟩
  by_cases hz : z ∈ (D N).boundedDenjoyDomain (denjoyGreenRadius p n) ∧ z ≠ (p : ℂ)
  · have hzm : z ∈ originalRadiusDomain E hE p n ∧ z ≠ (p : ℂ) := ⟨hsub hz.1,hz.2⟩
    simpa only [denjoyGreenStage, originalRadiusGreenStage, if_pos hz, if_pos hzm] using
      perronGreen_mono ((D N).isOpen_boundedDenjoyDomain _) ((D N).isBounded_boundedDenjoyDomain _)
        (originalRadiusDomain E hE p n).isOpen (isBounded_ball.subset sdiff_subset) hsub
        (physicalDenjoyDomain_barriers enum D labels ha hb hE hmin hU hk hk1 hden 0 _)
        ((D N).real_pole_mem_boundedDenjoy hpN n) (subset_closure hz.1)
  · simpa only [denjoyGreenStage, if_neg hz] using originalRadiusGreenStage_nonneg hE hp n z

theorem finitePrefixGreen_le_originalRadius {p : ℝ} (hp : (p : ℂ) ∈ (realCarrier E)ᶜ)
    (N : ℕ) (hpN : (p : ℂ) ∈ (D N).unboundedDenjoyDomain) (z : ℂ) :
    (D N).finiteDenjoyGreen p z ≤ originalRadiusGreen E hE p z := by
  unfold finiteDenjoyGreen
  apply ciSup_le
  intro n
  exact (prefixGreenStage_le_originalRadius enum D labels ha hb hE hmin hU hk hk1 hden hp N hpN n z).trans
    (le_ciSup (originalRadiusGreenStages_bddAbove enum D labels ha hb hE hmin hU hk hk1 hden hp z) n)

theorem originalRadiusGreen_eq_original {p : ℝ} (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) (z : ℂ) :
    originalRadiusGreen E hE p z = originalDenjoyGreen D p z := by
  classical
  have h0 : 0 ≤ originalRadiusGreen E hE p z :=
    (originalRadiusGreenStage_nonneg hE hp 0 z).trans
      (le_ciSup (originalRadiusGreenStages_bddAbove enum D labels ha hb hE hmin hU hk hk1 hden hp z) 0)
  apply le_antisymm
  · exact ciSup_le (fun n => originalRadiusGreenStage_le_original enum D labels ha hb hE hmin hU hk hk1 hden hp n z)
  · unfold originalDenjoyGreen
    apply ciSup_le
    intro N
    by_cases hpN : (p : ℂ) ∈ (D N).unboundedDenjoyDomain
    · simpa only [originalGreenStage, if_pos hpN] using
        finitePrefixGreen_le_originalRadius enum D labels ha hb hE hmin hU hk hk1 hden hp N hpN z
    · simpa only [originalGreenStage, if_neg hpN] using h0

theorem tendsto_originalRadiusGreenStages {p : ℝ} (hp : (p : ℂ) ∈ (realCarrier E)ᶜ) (z : ℂ) :
    Tendsto (fun n => originalRadiusGreenStage E hE p n z) atTop (𝓝 (originalDenjoyGreen D p z)) := by
  have ht : Tendsto (fun n => originalRadiusGreenStage E hE p n z) atTop (𝓝 (originalRadiusGreen E hE p z)) :=
    tendsto_atTop_ciSup (monotone_originalRadiusGreenStage enum D labels ha hb hE hmin hU hk hk1 hden hp z)
      (originalRadiusGreenStages_bddAbove enum D labels ha hb hE hmin hU hk hk1 hden hp z)
  simpa only [originalRadiusGreen_eq_original enum D labels ha hb hE hmin hU hk hk1 hden hp z] using ht

#print axioms prefixGreenStage_le_originalRadius
#print axioms finitePrefixGreen_le_originalRadius
#print axioms originalRadiusGreen_eq_original
#print axioms tendsto_originalRadiusGreenStages

end Cantor.InverseSpectral.InfiniteAbel
