module

public import Cantor.InverseSpectral.InfiniteAbel.MovingRetainedCharacterConvergence
public import Cantor.InverseSpectral.Comb.Symmetric.OriginalCorrectedLabels
public import Cantor.InverseSpectral.Comb.Symmetric.OriginalCorrectedConstruction

/-! # Genuine fixed-frequency corrected Abel convergence

The actual corrected finite spectra now supply exact retained labels,
physical endpoint limits, whole-plane Martin convergence and summable
retained heights. Instantiating the proved moving-series theorem gives
uniform convergence of each complete character coordinate on the full
divisor torus. No endpoint, harmonic-modulus or inverse assumption is
left in this implication from the constructed original-data witnesses.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)

def correctedAbelMap (n : ℕ) : Divisors ℕ → (ℕ → AddCircle (1 : ℝ)) :=
  extendedFiniteAbelMap (fun n => d.corrected (d.corrected_subsequence (n+1)))
    (fun n => d.labels (d.corrected_subsequence (n+1))) n

def originalAbelMap (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E) :
    Divisors ℕ → (ℕ → AddCircle (1 : ℝ)) :=
  actualInfiniteAbelMap hE hmin hU d.enumeration d.original d.labels d.original_left d.original_right
    d.densityConstant_pos d.densityConstant_le_one d.density

theorem tendstoUniformly_correctedAbelMap_coordinate
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E) (k : ℕ) :
    TendstoUniformly (fun n theta => d.correctedAbelMap n theta k)
      (fun theta => d.originalAbelMap hE hmin hU theta k) atTop := by
  have hshift : StrictMono (fun n : ℕ => n+1) := fun i j hij => Nat.add_lt_add_right hij 1
  have hN : Tendsto (fun n => d.corrected_subsequence (n+1)) atTop atTop :=
    d.corrected_subsequence_strictMono.tendsto_atTop.comp hshift.tendsto_atTop
  have hNpos (n : ℕ) : 0 < d.corrected_subsequence (n+1) :=
    (Nat.zero_lt_succ n).trans_le (d.corrected_subsequence_strictMono.id_le (n+1))
  apply tendstoUniformly_moving_retained_abel_coordinate hE hmin hU d.enumeration d.original d.labels
    d.original_left d.original_right d.original_budget d.densityConstant_pos d.densityConstant_le_one d.density
    hN hNpos (fun n => d.corrected (d.corrected_subsequence (n+1)))
    (fun n => d.labels (d.corrected_subsequence (n+1)))
    (fun j => (d.tendsto_shifted_extended_finite_endpoints hE hmin hU j).1)
    (fun j => (d.tendsto_shifted_extended_finite_endpoints hE hmin hU j).2)
    (d.corrected_martin_convergence.comp_tendsto hshift.tendsto_atTop)
    d.comb.height d.comb.height_summable (fun j => (d.height_pos j).le) ?_ k
  intro n j
  rw [d.corrected_height]
  simp only [Equiv.symm_apply_apply]

#print axioms tendstoUniformly_correctedAbelMap_coordinate

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
