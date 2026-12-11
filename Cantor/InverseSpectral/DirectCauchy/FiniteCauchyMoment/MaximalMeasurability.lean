module

public import Cantor.InverseSpectral.DirectCauchy.FiniteCauchyMoment.PoissonReproduction

/-! # Actual measurability of the literal upper cone supremum

For a fixed complex point the set of real cone centres admitting it is
open. Consequently every strict superlevel of the actual supremum is
open, even without continuity of the function being maximized.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Set TauCeti
open scoped Topology ENNReal

theorem lowerSemicontinuous_actual_nontangential_maximum {E : Type*} [ENorm E]
    (alpha : ℝ) (height : ℝ≥0∞) (u : ℂ→E) :
    LowerSemicontinuous (nontangentialMaximalFunction alpha height u) := by
  apply lowerSemicontinuous_iff_isOpen_preimage.mpr
  intro a
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  change a<nontangentialMaximalFunction alpha height u t at ht
  have hex : ∃z : ℂ,z∈nontangentialCone alpha height t ∧ a<‖u z‖ₑ := by
    simpa only [nontangentialMaximalFunction_def,lt_iSup_iff,exists_prop] using ht
  obtain ⟨z,hz,haz⟩ := hex
  obtain ⟨hy,hcone,hheight⟩ := mem_nontangentialCone.mp hz
  have ho : IsOpen {s : ℝ| |z.re-s|<alpha*z.im} :=
    isOpen_lt (continuous_const.sub continuous_id).abs continuous_const
  filter_upwards [ho.mem_nhds hcone] with s hs
  exact haz.trans_le (le_nontangentialMaximalFunction
    (u:=u) (mem_nontangentialCone.mpr ⟨hy,hs,hheight⟩))

theorem measurable_actual_nontangential_maximum {E : Type*} [ENorm E]
    (alpha : ℝ) (height : ℝ≥0∞) (u : ℂ→E) :
    Measurable (nontangentialMaximalFunction alpha height u) :=
  (lowerSemicontinuous_actual_nontangential_maximum alpha height u).measurable

#print axioms lowerSemicontinuous_actual_nontangential_maximum
#print axioms measurable_actual_nontangential_maximum

end Cantor.InverseSpectral.DirectCauchy
