module

public import Cantor.InverseSpectral.InfiniteAbel.ActualWidomCriticals
public import Cantor.InverseSpectral.InfiniteAbel.ActualCorrectedAbelConvergence

/-! # Genuine Green references for the constructed original spectral data

These are the critical points of Green with pole physical -1, the image
of compactified infinity. They are distinct from the Martin critical
points stored in the comb construction. Every reference and every
critical-value budget below is proved from the constructed original
data and its ordinary spectral hypotheses.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.Operators Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

def greenReference (j : ℕ) : ℝ :=
  negativePoleGreenReference d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density j

theorem greenReference_in_gap (j : ℕ) :
    d.greenReference hE hmin hU j∈Ioo (d.enumeration j).left (d.enumeration j).right :=
  (negativePoleGreenReference_spec d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density j).1

theorem greenReference_injective : Function.Injective (d.greenReference hE hmin hU) :=
  injective_negativePoleGreenReference d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density

theorem greenReference_range :
    Set.range (fun j=>(d.greenReference hE hmin hU j : ℂ))=
      {q : ℂ | q∈(realCarrier E)ᶜ ∧ q≠-1 ∧ fderiv ℝ (originalDenjoyGreen d.original (-1)) q=0} :=
  range_negativePoleGreenReference d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density

theorem summable_greenReference_values :
    Summable (fun j=>originalDenjoyGreen d.original (-1) (d.greenReference hE hmin hU j : ℂ)) :=
  summable_actual_green_critical_values d.enumeration d.original d.labels d.original_left d.original_right
    hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density d.original_budget
    d.original_subsequence_strictMono d.critical_convergence

#print axioms greenReference_in_gap
#print axioms greenReference_injective
#print axioms greenReference_range
#print axioms summable_greenReference_values

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
