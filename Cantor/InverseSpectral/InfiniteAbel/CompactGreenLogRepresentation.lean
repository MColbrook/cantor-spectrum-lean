module

public import Cantor.InverseSpectral.InfiniteAbel.LogPotentialHarmonic
public import Cantor.InverseSpectral.InfiniteAbel.ReflectedHarmonicUniqueness
public import Cantor.InverseSpectral.InfiniteAbel.KelvinGreenReflection

/-! # Genuine global compact Green logarithmic-potential representation

The actual log-data Dirichlet evaluation proves the identity on the
negative real axis. Both actual functions are harmonic off the compact
carrier and invariant under conjugation. Proved reflected harmonic
uniqueness extends the identity throughout the actual complement. The
measure is the genuine Dirichlet/RMK harmonic probability measure;
its logarithmic representation is a conclusion, not an input.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory TopologicalSpace
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal ComplexConjugate

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem compactLogPotential_eq_originalGreen {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) {z : ℂ}
    (hz : z∈(realCarrier (compactSpectrum E))ᶜ) :
    compactLogPotential (compactSpectrum E) mu z=
      originalKelvinGreen D z-originalGreenRegularPart D (-1) (-1) := by
  letI : IsProbabilityMeasure mu := hmu.1
  let u : ℂ → ℝ := fun w=>originalKelvinGreen D w-compactLogPotential (compactSpectrum E) mu w-
    originalGreenRegularPart D (-1) (-1)
  have hK := isClosed_compactSpectrum hE hmin
  have hK0 : compactSpectrum E⊆Ici (0 : ℝ) := fun t ht=>(compactSpectrum_subset_unit_interval hmin ht).1
  have hG := harmonicOnNhd_originalKelvinGreen enum D labels ha hb hE hmin hU hk hk1 hden
  have hP := compactLogPotential_harmonic (isCompact_compactSpectrum hE hmin) mu
  have hu : HarmonicOnNhd u (realCarrier (compactSpectrum E))ᶜ := by
    convert! (hG.sub hP).sub (harmonicOnNhd_const (originalGreenRegularPart D (-1) (-1))) using 1
  have hconj : ∀w,u (conj w)=u w := by
    intro w
    dsimp only [u]
    rw [originalKelvinGreen_conj enum D labels ha hb hE hmin hU hk hk1 hden w,
      compactLogPotential_conj]
  have hnegative : ∀x : ℝ,x<0 → u (x : ℂ)=0 := by
    intro x hx
    have h := compactLogPotential_eq_originalGreen_negative enum D labels ha hb hE hmin hU hk hk1 hden hmu hx
    dsimp only [u]
    rw [h]
    ring
  have hEq := harmonic_zero_of_reflected_negative_axis hK hK0 hu hconj hnegative hz
  change originalKelvinGreen D z-compactLogPotential (compactSpectrum E) mu z-
    originalGreenRegularPart D (-1) (-1)=0 at hEq
  linarith

theorem exists_actual_original_green_logpotential :
    ∃mu : Measure (compactSpectrum E),IsHarmonicMeasureAtInfinity (compactSpectrum E) mu ∧
      ∀z∈(realCarrier (compactSpectrum E))ᶜ,compactLogPotential (compactSpectrum E) mu z=
        originalKelvinGreen D z-originalGreenRegularPart D (-1) (-1) := by
  obtain ⟨mu,hmu⟩ := exists_actual_original_compact_harmonic_measure enum D labels ha hb hE hmin hU hk hk1 hden
  exact ⟨mu,hmu,fun z hz=>compactLogPotential_eq_originalGreen enum D labels ha hb hE hmin hU hk hk1 hden hmu hz⟩

#print axioms compactLogPotential_eq_originalGreen
#print axioms exists_actual_original_green_logpotential

end Cantor.InverseSpectral.InfiniteAbel
