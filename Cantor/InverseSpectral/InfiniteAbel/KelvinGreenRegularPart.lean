module

public import Cantor.InverseSpectral.InfiniteAbel.ActualGreenReferenceData
public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenRegularPart
public import Cantor.InverseSpectral.InfiniteAbel.KelvinLogIdentities
public import Cantor.InverseSpectral.InfiniteAbel.CompactLogHarmonic

/-! # The actual compact regular part of a physical Green pole

The exact logarithmic Kelvin identity cancels the physical pole and
gives its compact regular part. Harmonicity is transported from the
proved physical regular part, including the actual compact pole. No
compact Green regular-part oracle is introduced.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.MainAssembly Cantor.Operators Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy Cantor.InverseSpectral.HomogeneousPW
open scoped Topology ENNReal

variable {E : Set ℝ} (d : OriginalCorrectedData E)

def kelvinGreenRegularPart (p : ℝ) (w : ℂ) : ℝ :=
  originalGreenRegularPart d.original p (kelvinCoordinate w)-Real.log (p+1)+Real.log ‖w‖

theorem kelvinGreenRegularPart_identity {p : ℝ} (hp0 : 0≤p) {w : ℂ}
    (hw0 : w≠0) (hwq : w≠(spectralCompactification p:ℂ)) :
    d.kelvinGreenRegularPart p w=
      originalDenjoyGreen d.original p (kelvinCoordinate w)+
        Real.log ‖w-(spectralCompactification p:ℂ)‖ := by
  have hp1 : 0<p+1 := by linarith
  have hqpos : 0<spectralCompactification p := inv_pos.mpr hp1
  have hq0 : (spectralCompactification p:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hqpos.ne'
  have hqT : kelvinCoordinate (spectralCompactification p:ℂ)=(p:ℂ) :=
    kelvinCoordinate_compactification p
  have hwp : kelvinCoordinate w≠(p:ℂ) := by
    intro heq
    apply hwq
    exact kelvinCoordinate_injective (heq.trans hqT.symm)
  have hlogq : Real.log ‖(spectralCompactification p:ℂ)‖= -Real.log (p+1) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hqpos]
    change Real.log ((p+1)⁻¹)= -Real.log (p+1)
    rw [Real.log_inv]
  have hlog := log_norm_kelvin_sub hw0 hq0 hwq
  rw [hqT,hlogq] at hlog
  rw [kelvinGreenRegularPart,originalGreenRegularPart_of_ne d.original p hwp]
  linarith

theorem harmonicOnNhd_kelvinGreenRegularPart (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {p : ℝ} (hp : (p:ℂ)∈(realCarrier E)ᶜ) :
    HarmonicOnNhd (d.kelvinGreenRegularPart p) (realCarrier (compactSpectrum E))ᶜ := by
  have hden : ENNReal.ofReal d.densityConstant≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 zero_lt_one
  have hR := harmonicOnNhd_originalGreenRegularPart d.enumeration d.original d.labels
    d.original_left d.original_right hE hmin hU d.densityConstant_pos hden hp
  intro w hw
  have hw0 : w≠0 := by
    intro heq
    apply hw
    rw [heq]
    exact ⟨by simp,Or.inl rfl⟩
  have hTw : kelvinCoordinate w∈(realCarrier E)ᶜ :=
    fun ht => hw ((mem_compactCarrier_iff_kelvinCoordinate hw0).mpr ht)
  have hcomp := harmonicAt_comp_analyticAt (hR _ hTw)
    ((analyticAt_id.inv hw0).sub analyticAt_const)
  have hlog : HarmonicAt (fun z : ℂ => Real.log ‖z‖) w := by
    simpa only [sub_zero] using!
      harmonicAt_log_norm_sub_of_finrank_eq_two (E:=ℂ) (by simp) hw0
  have ht := (hcomp.sub (harmonicAt_const (Real.log (p+1)))).add hlog
  simpa only [kelvinGreenRegularPart,kelvinCoordinate,Function.comp_def,Pi.sub_apply,Pi.add_apply] using! ht

#print axioms kelvinGreenRegularPart_identity
#print axioms harmonicOnNhd_kelvinGreenRegularPart

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
