module

public import Cantor.InverseSpectral.HomogeneousPW.PoissonLower
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Actual compact continuous boundary data retaining positive mass

Inner regularity selects a genuine compact subset of an open set.
Urysohn's lemma supplies actual continuous data between zero and one,
supported inside that set and with the required integral. No continuous
approximation assumption is introduced.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology
open scoped Topology ENNReal NNReal

theorem exists_compact_boundary_density {U : Set ℝ} (hU : IsOpen U)
    (hfinite : volume U≠∞) {m : ℝ} (hm : 0≤m) (hmass : m<volume.real U) :
    ∃f : ℝ→ℝ≥0, Continuous f ∧ HasCompactSupport (fun x=>(f x:ℝ)) ∧
      Function.support (fun x=>(f x:ℝ))⊆U ∧ (∀x,(f x:ℝ)≤1) ∧
      m<∫x,(f x:ℝ) := by
  have hmass' : ENNReal.ofReal m<volume U := by
    rw [←ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfinite,ENNReal.toReal_ofReal hm]
    exact hmass
  obtain ⟨K,hKU,hK,hKm⟩ := hU.exists_lt_isCompact hmass'
  obtain ⟨g,hgK,hgc,hgU,hg01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
  let f : ℝ→ℝ≥0 := fun x=>⟨g x,(hg01 x).1⟩
  have hfc : Continuous f := g.continuous.subtype_mk _
  have hcompact : HasCompactSupport (fun x=>(f x:ℝ)) := hgc
  have hsupport : Function.support (fun x=>(f x:ℝ))⊆U :=
    (subset_tsupport (g:ℝ→ℝ)).trans hgU
  have hmint : m<volume.real K := by
    have hKfin : volume K≠∞ := ne_of_lt hK.measure_lt_top
    have hreal := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hKfin).mpr hKm
    simpa only [measureReal_def,ENNReal.toReal_ofReal hm] using hreal
  have hKi : ∫x in K,g x=volume.real K := by
    calc
      _ =∫_ in K,(1:ℝ) := setIntegral_congr_fun hK.measurableSet (fun x hx=>hgK hx)
      _ =_ := by simp
  refine ⟨f,hfc,hcompact,hsupport,fun x=>(hg01 x).2,?_⟩
  have hglobal : ∫x in K,g x≤∫x,g x :=
    setIntegral_le_integral (g.continuous.integrable_of_hasCompactSupport hgc)
      (Filter.Eventually.of_forall fun x=>(hg01 x).1)
  exact hmint.trans_le (hKi ▸ hglobal)

#print axioms exists_compact_boundary_density

end Cantor.InverseSpectral.HomogeneousPW
