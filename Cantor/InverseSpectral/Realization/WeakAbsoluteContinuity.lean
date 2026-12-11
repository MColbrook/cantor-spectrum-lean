module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Uniform absolute continuity survives actual weak convergence

This is the measure-theoretic bridge for uniformly L^p-bounded Poisson
regularizations, with p>1. The proof uses the actual Portmanteau inequality
on open sets and outer regularity of the reference measure. Mere absolute
continuity of each approximant would not suffice.
-/

@[expose] public section

namespace Cantor.InverseSpectral.Realization

open Filter MeasureTheory Set
open scoped Topology ENNReal

/-- A weak limit of uniformly absolutely continuous probability measures is
absolutely continuous. It is enough to control all open sets uniformly. -/
theorem absolutelyContinuous_of_tendsto_uniform_open
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {nu : Measure X} [Measure.OuterRegular nu]
    {mu : ProbabilityMeasure X} {muN : ℕ → ProbabilityMeasure X}
    (hlim : Tendsto muN atTop (𝓝 mu))
    (huniform : ∀ epsilon : ℝ≥0∞, 0<epsilon → ∃ delta : ℝ≥0∞, 0<delta ∧
      ∀ n : ℕ, ∀ U : Set X, IsOpen U → nu U<delta → (muN n : Measure X) U ≤ epsilon) :
    (mu : Measure X) ≪ nu := by
  intro A hA
  apply le_antisymm ?_ bot_le
  apply le_of_forall_gt
  intro epsilon hepsilon
  obtain ⟨eta,heta,hetaepsilon⟩ := exists_between hepsilon
  obtain ⟨delta,hdelta,hsmall⟩ := huniform eta heta
  obtain ⟨U,hAU,hU,hnuU⟩ := A.exists_isOpen_lt_of_lt (μ := nu) delta (by simpa only [hA] using hdelta)
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hU
  have hli : atTop.liminf (fun n => (muN n : Measure X) U) ≤ eta := by
    have hb : ∀ᶠ n in (atTop : Filter ℕ), (muN n : Measure X) U ≤ eta :=
      Eventually.of_forall fun n => hsmall n U hU hnuU
    have h := liminf_le_liminf hb
    simpa only [liminf_const] using h
  exact ((measure_mono hAU).trans (hport.trans hli)).trans_lt hetaepsilon

#print axioms absolutelyContinuous_of_tendsto_uniform_open

/-- Finite-measure Portmanteau on open sets when all masses agree. The
complement argument adapts Mathlib's probability-measure Portmanteau proof. -/
theorem finiteMeasure_le_liminf_open_of_tendsto_constant_mass
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {mu : FiniteMeasure X} {muN : ℕ → FiniteMeasure X}
    (hlim : Tendsto muN atTop (𝓝 mu))
    (hmass : ∀ n, (muN n : Measure X) univ = (mu : Measure X) univ)
    {U : Set X} (hU : IsOpen U) :
    (mu : Measure X) U ≤ atTop.liminf (fun n => (muN n : Measure X) U) := by
  have hclosed := FiniteMeasure.limsup_measure_closed_le_of_tendsto hlim hU.isClosed_compl
  have heq : (mu : Measure X) U = (mu : Measure X) univ-(mu : Measure X) Uᶜ := by
    simpa only [compl_compl] using
      (measure_compl hU.measurableSet.compl (measure_ne_top (mu : Measure X) Uᶜ))
  have heqN (n : ℕ) : (muN n : Measure X) U =
      (mu : Measure X) univ-(muN n : Measure X) Uᶜ := by
    simpa only [compl_compl, hmass n] using
      (measure_compl hU.measurableSet.compl (measure_ne_top (muN n : Measure X) Uᶜ))
  simp_rw [heqN]
  rw [heq]
  have hmap : (mu : Measure X) univ-atTop.limsup (fun n => (muN n : Measure X) Uᶜ) =
      atTop.liminf (fun n => (mu : Measure X) univ-(muN n : Measure X) Uᶜ) := by
    exact antitone_const_tsub.map_limsup_of_continuousAt (F := (atTop : Filter ℕ))
      (fun n => (muN n : Measure X) Uᶜ)
      (ENNReal.continuous_sub_left (measure_ne_top (mu : Measure X) univ)).continuousAt
  have hanti : (mu : Measure X) univ-(mu : Measure X) Uᶜ ≤
      (mu : Measure X) univ-atTop.limsup (fun n => (muN n : Measure X) Uᶜ) :=
    antitone_const_tsub hclosed
  rw [← hmap]
  exact hanti

/-- Uniform absolute continuity survives actual weak convergence of finite
measures of a fixed mass, including mass zero. -/
theorem finite_absolutelyContinuous_of_tendsto_uniform_open_constant_mass
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {nu : Measure X} [Measure.OuterRegular nu]
    {mu : FiniteMeasure X} {muN : ℕ → FiniteMeasure X}
    (hlim : Tendsto muN atTop (𝓝 mu))
    (hmass : ∀ n, (muN n : Measure X) univ = (mu : Measure X) univ)
    (huniform : ∀ epsilon : ℝ≥0∞, 0<epsilon → ∃ delta : ℝ≥0∞, 0<delta ∧
      ∀ n : ℕ, ∀ U : Set X, IsOpen U → nu U<delta → (muN n : Measure X) U ≤ epsilon) :
    (mu : Measure X) ≪ nu := by
  intro A hA
  apply le_antisymm ?_ bot_le
  apply le_of_forall_gt
  intro epsilon hepsilon
  obtain ⟨eta,heta,hetaepsilon⟩ := exists_between hepsilon
  obtain ⟨delta,hdelta,hsmall⟩ := huniform eta heta
  obtain ⟨U,hAU,hU,hnuU⟩ := A.exists_isOpen_lt_of_lt (μ := nu) delta (by simpa only [hA] using hdelta)
  have hport := finiteMeasure_le_liminf_open_of_tendsto_constant_mass hlim hmass hU
  have hli : atTop.liminf (fun n => (muN n : Measure X) U) ≤ eta := by
    have hb : ∀ᶠ n in (atTop : Filter ℕ), (muN n : Measure X) U ≤ eta :=
      Eventually.of_forall fun n => hsmall n U hU hnuU
    have h := liminf_le_liminf hb
    simpa only [liminf_const] using h
  exact ((measure_mono hAU).trans (hport.trans hli)).trans_lt hetaepsilon

#print axioms finiteMeasure_le_liminf_open_of_tendsto_constant_mass
#print axioms finite_absolutelyContinuous_of_tendsto_uniform_open_constant_mass

end Cantor.InverseSpectral.Realization
