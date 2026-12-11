module

public import Cantor.InverseSpectral.DirectCauchy.Compactification
public import Cantor.InverseSpectral.Realization.Boundary.Contraction
public import Mathlib.Analysis.Normed.Field.Lemmas

/-! # Exact inversion between the original and compact Denjoy carriers -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter Metric Set
open Cantor.InverseSpectral.DirectCauchy Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

def kelvinCoordinate (w : ℂ) : ℂ := w⁻¹-1

theorem kelvinCoordinate_compactification (x : ℝ) :
    kelvinCoordinate (spectralCompactification x : ℂ) = (x : ℂ) := by
  simp [kelvinCoordinate, spectralCompactification]

theorem kelvinCoordinate_ne_negative_one {w : ℂ} (hw : w ≠ 0) : kelvinCoordinate w ≠ -1 := by
  intro heq
  have hi : w⁻¹ = 0 := by
    have h := congrArg (fun z : ℂ => z+1) heq
    simpa only [kelvinCoordinate, sub_add_cancel, neg_add_cancel] using h
  exact hw (inv_eq_zero.mp hi)

theorem mem_compactCarrier_iff_kelvinCoordinate {E : Set ℝ} {w : ℂ} (hw : w ≠ 0) :
    w ∈ realCarrier (compactSpectrum E) ↔ kelvinCoordinate w ∈ realCarrier E := by
  constructor
  · intro hK
    have hwreal : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hK.1])
    rcases hK.2 with hzero | ⟨x, hx, hxw⟩
    · have h : w = 0 := by simpa only [hzero, ofReal_zero] using hwreal
      exact False.elim (hw h)
    · have hrepr : w = (spectralCompactification x : ℂ) :=
        hwreal.trans (congrArg Complex.ofReal hxw.symm)
      rw [hrepr, kelvinCoordinate_compactification]
      exact ⟨by simp, hx⟩
  · intro hE
    have hreal : kelvinCoordinate w = ((kelvinCoordinate w).re : ℂ) :=
      Complex.ext (by simp) (by simp [hE.1])
    have hrepr : w = (spectralCompactification (kelvinCoordinate w).re : ℂ) := by
      have h := congrArg (fun z : ℂ => (z+1)⁻¹) hreal
      simpa only [kelvinCoordinate, sub_add_cancel, inv_inv, spectralCompactification,
        ofReal_inv, ofReal_add, ofReal_one] using h
    rw [hrepr]
    exact ⟨by simp, Or.inr ⟨(kelvinCoordinate w).re, hE.2, rfl⟩⟩

theorem tendsto_kelvinCoordinate_zero_cobounded :
    Tendsto kelvinCoordinate (𝓝[≠] (0 : ℂ)) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have hinv : Tendsto (fun w : ℂ => ‖w⁻¹‖) (𝓝[≠] (0 : ℂ)) atTop :=
    tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [hinv.eventually_ge_atTop (b+1)] with w hw
  have htri := norm_le_norm_sub_add (w⁻¹) (1 : ℂ)
  rw [norm_one] at htri
  change b ≤ ‖w⁻¹-1‖
  linarith

#print axioms kelvinCoordinate_compactification
#print axioms kelvinCoordinate_ne_negative_one
#print axioms mem_compactCarrier_iff_kelvinCoordinate
#print axioms tendsto_kelvinCoordinate_zero_cobounded

end Cantor.InverseSpectral.InfiniteAbel
