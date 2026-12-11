module

public import Cantor.InverseSpectral.InfiniteAbel.KelvinGreenNormalization
public import Cantor.InverseSpectral.InfiniteAbel.PhysicalCompactDatum
public import TauCeti.Analysis.InnerProductSpace.Harmonic.RemovableSingularity
public import Cantor.InverseSpectral.HomogeneousPW.HarmonicComposition

/-! # Genuine bounded Dirichlet pullback from the compactified spectrum

The compact solver has an actual value at infinity. Setting the physical
pullback to this value at -1 removes its bounded harmonic puncture.
Its physical infinity limit is the compact solution's true value at 0.
All continuity, harmonicity and range bounds are proved for this actual
construction, rather than supplied as a conformal transport assumption.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.DirectCauchy
open Cantor.InverseSpectral.HomogeneousPW
open scoped Topology

def physicalDirichletPullback (H : ℂ → ℝ) (L : ℝ) : ℂ → ℝ :=
  Function.update (fun z : ℂ => H ((z+1)⁻¹)) (-1) L

theorem tendsto_physicalCompactification_at_negative_one :
    Tendsto (fun z : ℂ => (z+1)⁻¹) (𝓝[≠] (-1 : ℂ)) (cobounded ℂ) := by
  have ht : Tendsto (fun z : ℂ => z+1) (𝓝[≠] (-1 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [id_eq, neg_add_cancel] using
        ((continuousAt_id.add_const (1 : ℂ)).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[≠] (-1 : ℂ) ≤ 𝓝 (-1)))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change z+1 ≠ 0
      intro heq
      apply hz
      change z = -1
      linear_combination heq
  exact tendsto_inv₀_nhdsNE_zero.comp ht

theorem continuous_physicalDirichletPullback {H : ℂ → ℝ} (hc : Continuous H)
    {L : ℝ} (ht : Tendsto H (cobounded ℂ) (𝓝 L)) : Continuous (physicalDirichletPullback H L) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = -1
  · subst z
    exact continuousAt_update_same.mpr (ht.comp tendsto_physicalCompactification_at_negative_one)
  · apply (continuousAt_update_of_ne hz).mpr
    exact hc.continuousAt.comp ((continuousAt_id.add_const 1).inv₀ (by
      intro heq
      simp only [id_eq] at heq
      apply hz
      linear_combination heq))

theorem physicalDirichletPullback_range {H : ℂ → ℝ} {M L : ℝ}
    (hb : ∀ z, H z ∈ Icc 0 M) (ht : Tendsto H (cobounded ℂ) (𝓝 L)) (z : ℂ) :
    physicalDirichletPullback H L z ∈ Icc 0 M := by
  have hL0 : 0 ≤ L := ge_of_tendsto ht (Eventually.of_forall (fun z => (hb z).1))
  have hLM : L ≤ M := le_of_tendsto ht (Eventually.of_forall (fun z => (hb z).2))
  have hL : L ∈ Icc 0 M := ⟨hL0, hLM⟩
  by_cases hz : z = -1
  · simpa only [physicalDirichletPullback, hz, Function.update_self] using hL
  · simpa only [physicalDirichletPullback, Function.update_of_ne hz] using hb ((z+1)⁻¹)

theorem harmonicOnNhd_physicalDirichletPullback {E : Set ℝ} (hE : IsClosed E) (hmin : IsLeast E 0)
    {H : ℂ → ℝ} (hh : HarmonicOnNhd H (realCarrier (compactSpectrum E))ᶜ)
    {L : ℝ} (ht : Tendsto H (cobounded ℂ) (𝓝 L)) :
    HarmonicOnNhd (physicalDirichletPullback H L) (realCarrier E)ᶜ := by
  let F : ℂ → ℝ := fun z => H ((z+1)⁻¹)
  have hΩ : IsOpen (realCarrier E)ᶜ := (isClosed_realCarrier hE).isOpen_compl
  have hpΩ : (-1 : ℂ) ∈ (realCarrier E)ᶜ := by
    intro h
    have h0 := hmin.2 h.2
    norm_num at h0
  have hF : HarmonicOnNhd F ((realCarrier E)ᶜ \ {(-1 : ℂ)}) := by
    intro z hz
    have hz0 : z+1 ≠ 0 := by intro heq; apply hz.2; change z = -1; linear_combination heq
    have hw : (z+1)⁻¹ ≠ 0 := inv_ne_zero hz0
    have hwΩ : (z+1)⁻¹ ∈ (realCarrier (compactSpectrum E))ᶜ := by
      intro h
      have h' := (mem_compactCarrier_iff_kelvinCoordinate hw).mp h
      apply hz.1
      simpa [kelvinCoordinate] using h'
    exact harmonicAt_comp_analyticAt (hh _ hwΩ) ((analyticAt_id.add analyticAt_const).inv hz0)
  exact harmonicOnNhd_update_of_tendsto (by simp) (hΩ.mem_nhds hpΩ) hF
    (ht.comp tendsto_physicalCompactification_at_negative_one)

theorem tendsto_physicalDirichletPullback_cobounded_zero {H : ℂ → ℝ} (hc : Continuous H)
    (h0 : H 0 = 0) (L : ℝ) : Tendsto (physicalDirichletPullback H L) (cobounded ℂ) (𝓝 0) := by
  have ht := hc.continuousAt.tendsto.comp tendsto_complexCompactification_cobounded
  rw [h0] at ht
  apply ht.congr'
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (2 : ℝ)] with z hz
  have hne : z ≠ -1 := by intro h; rw [h] at hz; norm_num at hz
  exact (Function.update_of_ne hne _ _).symm

#print axioms tendsto_physicalCompactification_at_negative_one
#print axioms continuous_physicalDirichletPullback
#print axioms physicalDirichletPullback_range
#print axioms harmonicOnNhd_physicalDirichletPullback
#print axioms tendsto_physicalDirichletPullback_cobounded_zero

end Cantor.InverseSpectral.InfiniteAbel
