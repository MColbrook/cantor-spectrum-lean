module

public import Cantor.InverseSpectral.InfiniteAbel.KelvinGreenBoundary
public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenBoundary

/-! # The genuine global compactified Green potential

The actual zero limit at the added compact point combines with the
original Green kernel's proved continuity away from its pole. The
literal pullback is continuous and nonnegative on the whole plane,
zero on the actual compact carrier, harmonic off it, and subharmonic
on the whole plane. These conclusions supply an actual potential,
rather than a hypothesized equilibrium or harmonic measure.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.HomogeneousPW
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem originalKelvinGreen_nonneg (w : ℂ) : 0 ≤ originalKelvinGreen D w := by
  have hden0 : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1) := by
    simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num)
  exact originalDenjoyGreen_nonneg enum D labels ha hb hE hmin hk hden0 (-1) _

omit hE hU hk hk1 hden in
theorem originalKelvinGreen_zero_on_carrier {w : ℂ} (hw : w ∈ realCarrier (compactSpectrum E)) :
    originalKelvinGreen D w = 0 := by
  by_cases hw0 : w = 0
  · simpa only [hw0] using originalKelvinGreen_zero D
  · exact originalDenjoyGreen_zero_on_original enum D labels ha hb hmin (-1)
      ((mem_compactCarrier_iff_kelvinCoordinate hw0).mp hw)

theorem continuous_originalKelvinGreen : Continuous (originalKelvinGreen D) := by
  have hp : ((-1 : ℝ) : ℂ) ∈ (realCarrier E)ᶜ := by
    intro h
    have h0 := hmin.2 h.2
    norm_num at h0
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst w
    rw [ContinuousAt, originalKelvinGreen_zero]
    exact originalKelvinGreen_tendsto_zero enum D labels ha hb hE hmin hk hk1 hden
  · have hφ : ContinuousAt kelvinCoordinate w := (continuousAt_inv₀ hw).sub_const 1
    have hne : kelvinCoordinate w ≠ ((-1 : ℝ) : ℂ) := by
      simpa only [ofReal_neg, ofReal_one] using kelvinCoordinate_ne_negative_one hw
    exact (continuousAt_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hk1 hden hp hne).comp hφ

theorem harmonicOnNhd_originalKelvinGreen :
    HarmonicOnNhd (originalKelvinGreen D) (realCarrier (compactSpectrum E))ᶜ := by
  have hden0 : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1) := by
    simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num)
  have hp : ((-1 : ℝ) : ℂ) ∈ (realCarrier E)ᶜ := by
    intro h
    have h0 := hmin.2 h.2
    norm_num at h0
  intro w hwK
  have hw : w ≠ 0 := by
    intro heq
    apply hwK
    rw [heq]
    exact ⟨by simp, Or.inl rfl⟩
  have hφK : kelvinCoordinate w ∈ (realCarrier E)ᶜ :=
    fun h => hwK ((mem_compactCarrier_iff_kelvinCoordinate hw).mpr h)
  have hne : kelvinCoordinate w ≠ ((-1 : ℝ) : ℂ) := by
    simpa only [ofReal_neg, ofReal_one] using kelvinCoordinate_ne_negative_one hw
  exact harmonicAt_comp_analyticAt (u := originalDenjoyGreen D (-1)) (f := kelvinCoordinate)
    (harmonicOnNhd_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hden0 hp _ ⟨hφK, hne⟩)
    ((analyticAt_id.inv hw).sub analyticAt_const)

theorem subharmonicOn_originalKelvinGreen : SubharmonicOn (originalKelvinGreen D) univ := by
  refine ⟨(continuous_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden).continuousOn,
    fun w _ => ?_⟩
  by_cases hwK : w ∈ realCarrier (compactSpectrum E)
  · apply Eventually.frequently
    apply Eventually.of_forall
    intro r
    rw [originalKelvinGreen_zero_on_carrier enum D labels ha hb hmin hwK]
    exact average_nonneg (originalKelvinGreen_nonneg enum D labels ha hb hE hmin hU hk hk1 hden)
  · exact (harmonicOnNhd_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden).subharmonicOn.frequently_le_setAverage w hwK

#print axioms originalKelvinGreen_nonneg
#print axioms originalKelvinGreen_zero_on_carrier
#print axioms continuous_originalKelvinGreen
#print axioms harmonicOnNhd_originalKelvinGreen
#print axioms subharmonicOn_originalKelvinGreen

end Cantor.InverseSpectral.InfiniteAbel
