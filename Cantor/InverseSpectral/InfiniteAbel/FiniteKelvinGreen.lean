module

public import Cantor.InverseSpectral.InfiniteAbel.KelvinCoordinates
public import Cantor.Operators.FiniteDenjoyGreenContinuity
public import Cantor.Operators.RayGreenAtInfinity
public import Cantor.InverseSpectral.HomogeneousPW.HarmonicComposition

/-! # Actual finite compactified Green functions and their genuine value at zero

The final spectral ray bounds each genuine finite Green kernel by an
explicit slit-ray Green function tending to zero at planar infinity.
Inversion therefore constructs a continuous value zero at the added
compactification point. The pullback is harmonic off the actual compact
carrier and subharmonic on the whole plane, with logarithmic pole moved
to infinity. No boundary continuity at the added point is postulated.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy Cantor.InverseSpectral.Realization.Boundary
open Cantor.InverseSpectral.HomogeneousPW
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem tendsto_finiteDenjoyGreen_cobounded {p : ℝ} (hp : (p : ℂ) ∈ D.unboundedDenjoyDomain) :
    Tendsto (D.finiteDenjoyGreen p) (cobounded ℂ) (𝓝 0) := by
  have hRay := tendsto_rayGreen_cobounded (D.real_pole_lt_finalBandRayStart hp)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun z => ha.trans_le (D.finiteDenjoyGreen_nonneg hp z))
  · intro b hb
    filter_upwards [(tendsto_order.mp hRay).2 b hb,
      tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖(p : ℂ)‖] with z hz hnorm
    have hzp : z ≠ (p : ℂ) := by intro heq; rw [heq] at hnorm; exact (lt_irrefl _ hnorm)
    exact (D.finiteDenjoyGreen_le_rayGreen hp hzp).trans_lt hz

def finiteKelvinGreen (w : ℂ) : ℝ := D.finiteDenjoyGreen (-1) (kelvinCoordinate w)

theorem negative_one_mem_unboundedDenjoyDomain : ((-1 : ℝ) : ℂ) ∈ D.unboundedDenjoyDomain := by
  intro h
  have h0 : 0 ≤ (-1 : ℝ) := h.2.1
  norm_num at h0

theorem finiteKelvinGreen_zero : D.finiteKelvinGreen 0 = 0 := by
  simp [finiteKelvinGreen, kelvinCoordinate, finiteDenjoyGreen, denjoyGreenStage]

theorem finiteKelvinGreen_nonneg (w : ℂ) : 0 ≤ D.finiteKelvinGreen w :=
  D.finiteDenjoyGreen_nonneg D.negative_one_mem_unboundedDenjoyDomain _

theorem finiteKelvinGreen_zero_on_carrier {w : ℂ} (hw : w ∈ realCarrier (compactSpectrum D.finiteBands)) :
    D.finiteKelvinGreen w = 0 := by
  by_cases hw0 : w = 0
  · simpa only [hw0] using D.finiteKelvinGreen_zero
  · exact D.finiteDenjoyGreen_eq_zero_on_carrier (-1)
      ((mem_compactCarrier_iff_kelvinCoordinate hw0).mp hw)

theorem continuous_finiteKelvinGreen : Continuous D.finiteKelvinGreen := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst w
    rw [continuousAt_iff_punctured_nhds, D.finiteKelvinGreen_zero]
    exact (D.tendsto_finiteDenjoyGreen_cobounded D.negative_one_mem_unboundedDenjoyDomain).comp
      tendsto_kelvinCoordinate_zero_cobounded
  · have hφ : ContinuousAt kelvinCoordinate w := (continuousAt_inv₀ hw).sub_const 1
    have hne : kelvinCoordinate w ≠ ((-1 : ℝ) : ℂ) := by
      simpa only [ofReal_neg, ofReal_one] using kelvinCoordinate_ne_negative_one hw
    exact (D.continuousAt_finiteDenjoyGreen D.negative_one_mem_unboundedDenjoyDomain hne).comp hφ

theorem harmonicOnNhd_finiteKelvinGreen :
    HarmonicOnNhd D.finiteKelvinGreen (realCarrier (compactSpectrum D.finiteBands))ᶜ := by
  intro w hwK
  have hw : w ≠ 0 := by
    intro heq
    apply hwK
    rw [heq]
    exact ⟨by simp, Or.inl rfl⟩
  have hφK : kelvinCoordinate w ∈ D.unboundedDenjoyDomain :=
    fun h => hwK ((mem_compactCarrier_iff_kelvinCoordinate hw).mpr h)
  have hne : kelvinCoordinate w ≠ ((-1 : ℝ) : ℂ) := by
    simpa only [ofReal_neg, ofReal_one] using kelvinCoordinate_ne_negative_one hw
  exact harmonicAt_comp_analyticAt (u := D.finiteDenjoyGreen (-1)) (f := kelvinCoordinate)
    (D.harmonicOnNhd_finiteDenjoyGreen D.negative_one_mem_unboundedDenjoyDomain _ ⟨hφK, hne⟩)
    ((analyticAt_id.inv hw).sub analyticAt_const)

theorem subharmonicOn_finiteKelvinGreen : SubharmonicOn D.finiteKelvinGreen univ := by
  refine ⟨D.continuous_finiteKelvinGreen.continuousOn, fun w _ => ?_⟩
  by_cases hwK : w ∈ realCarrier (compactSpectrum D.finiteBands)
  · apply Eventually.frequently
    apply Eventually.of_forall
    intro r
    rw [D.finiteKelvinGreen_zero_on_carrier hwK]
    exact average_nonneg D.finiteKelvinGreen_nonneg
  · exact D.harmonicOnNhd_finiteKelvinGreen.subharmonicOn.frequently_le_setAverage w hwK

#print axioms tendsto_finiteDenjoyGreen_cobounded
#print axioms negative_one_mem_unboundedDenjoyDomain
#print axioms finiteKelvinGreen_zero
#print axioms finiteKelvinGreen_nonneg
#print axioms finiteKelvinGreen_zero_on_carrier
#print axioms continuous_finiteKelvinGreen
#print axioms harmonicOnNhd_finiteKelvinGreen
#print axioms subharmonicOn_finiteKelvinGreen

end Cantor.InverseSpectral.Realization.FiniteGapData
