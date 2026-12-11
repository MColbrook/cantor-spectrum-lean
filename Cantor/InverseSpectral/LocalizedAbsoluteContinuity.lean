module

public import Cantor.InverseSpectral.Realization.WeakAbsoluteContinuity

/-! # Local uniform absolute continuity passes to an actual weak limit

Uniform density control is needed only on open subsets of the selected open
arc. The approximating measures retain their original common total mass;
no weighted-measure normalization or new weak-convergence premise is needed.
-/

@[expose] public section

namespace Cantor.InverseSpectral

open Filter MeasureTheory Set
open Cantor.InverseSpectral.Realization
open scoped Topology ENNReal

theorem finite_restrict_absolutelyContinuous_of_uniform_open_constant_mass
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {nu : Measure X} [Measure.OuterRegular nu]
    {mu : FiniteMeasure X} {muN : ℕ→FiniteMeasure X} {O : Set X}
    (hO : IsOpen O) (hlim : Tendsto muN atTop (𝓝 mu))
    (hmass : ∀ n, (muN n:Measure X) univ=(mu:Measure X) univ)
    (huniform : ∀ epsilon : ℝ≥0∞, 0<epsilon → ∃ delta : ℝ≥0∞, 0<delta ∧
      ∀ n : ℕ, ∀ U : Set X, IsOpen U → U⊆O → nu U<delta →
        (muN n:Measure X) U ≤ epsilon) :
    (mu:Measure X).restrict O ≪ nu := by
  intro A hA
  rw [Measure.restrict_apply' hO.measurableSet]
  apply le_antisymm ?_ bot_le
  apply le_of_forall_gt
  intro epsilon hepsilon
  obtain ⟨eta,heta,hetaepsilon⟩ := exists_between hepsilon
  obtain ⟨delta,hdelta,hsmall⟩ := huniform eta heta
  have hnull : nu (A∩O)=0 := measure_mono_null inter_subset_left hA
  obtain ⟨U,hAU,hU,hnuU⟩ := (A∩O).exists_isOpen_lt_of_lt (μ:=nu) delta
    (by simpa only [hnull] using hdelta)
  have hW : IsOpen (U∩O) := hU.inter hO
  have hnuW : nu (U∩O)<delta := (measure_mono inter_subset_left).trans_lt hnuU
  have hport := finiteMeasure_le_liminf_open_of_tendsto_constant_mass hlim hmass hW
  have hli : atTop.liminf (fun n => (muN n:Measure X) (U∩O))≤eta := by
    have hb : ∀ᶠ n in (atTop:Filter ℕ), (muN n:Measure X) (U∩O)≤eta :=
      Eventually.of_forall (fun n => hsmall n (U∩O) hW inter_subset_right hnuW)
    have h := liminf_le_liminf hb
    simpa only [liminf_const] using h
  have hsub : A∩O⊆U∩O := fun x hx => ⟨hAU hx,hx.2⟩
  exact ((measure_mono hsub).trans (hport.trans hli)).trans_lt hetaepsilon

#print axioms finite_restrict_absolutelyContinuous_of_uniform_open_constant_mass

end Cantor.InverseSpectral
