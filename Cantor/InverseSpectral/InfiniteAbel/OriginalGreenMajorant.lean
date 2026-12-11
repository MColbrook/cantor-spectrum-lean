module

public import Cantor.Operators.FiniteDenjoyGreenLimit
public import Cantor.InverseSpectral.HomogeneousPW.GreenMajorantComparison

/-! # A genuine common logarithmic majorant for actual finite Green kernels

Any bounded positive-Lebesgue piece of the actual spectral carrier gives
a harmonic logarithmic majorant. Canonical Perron comparison bounds every
bounded Green stage and hence its actual unbounded exhaustion. The same
piece can be chosen in the original set for all finite-prefix spectra,
so this bound does not grow with the number of retained gaps.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.Operators Cantor.InverseSpectral.HomogeneousPW
open scoped Topology

theorem finiteDenjoyGreen_le_logGreenMajorant {N : ℕ} (D : FiniteGapData N)
    {A : Set ℝ} (hA : MeasurableSet A) {p d : ℝ} (hd : 0 < d)
    (hsub : A ⊆ D.finiteBands ∩ Icc (p-2*d) (p+2*d)) (hm : 0 < volume.real A)
    (hp : (p : ℂ) ∈ D.unboundedDenjoyDomain) {z : ℂ} (hz : z ≠ (p : ℂ)) :
    D.finiteDenjoyGreen p z ≤ logGreenMajorant A p d z := by
  classical
  have hinterval := hsub.trans inter_subset_right
  have hb : IsBounded A := (isCompact_Icc : IsCompact (Icc (p-2*d) (p+2*d))).isBounded.subset hinterval
  apply ciSup_le
  intro n
  by_cases hzin : z ∈ D.boundedDenjoyDomain (denjoyGreenRadius p n) ∧ z ≠ (p : ℂ)
  · rw [denjoyGreenStage, ite_eq_left hzin]
    let w : ℂ → ℝ := fun q => 1+Real.log (8*d/volume.real A)+boundaryLogPotential A q
    have hw : HarmonicOnNhd w (D.boundedDenjoyDomain (denjoyGreenRadius p n)) :=
      (harmonicOnNhd_const _).add
        (D.boundaryLogPotential_harmonic_boundedDenjoy hA hb (hsub.trans inter_subset_left) _)
    have hmajor : ∀ q ∈ D.boundedDenjoyDomain (denjoyGreenRadius p n),
        q ≠ (p : ℂ) → poleLog (p : ℂ) q ≤ w q := by
      intro q _ hq
      have h := logGreenMajorant_nonneg hA hd hinterval hm hq
      change Real.log ‖q-(p : ℂ)‖ ≤ 1+Real.log (8*d/volume.real A)+boundaryLogPotential A q
      dsimp only [logGreenMajorant] at h
      linarith
    exact perronGreen_le_harmonic_majorant (D.isOpen_boundedDenjoyDomain _)
      (D.isBounded_boundedDenjoyDomain _) (D.real_pole_mem_boundedDenjoy hp n) hw hmajor hzin.1
  · rw [denjoyGreenStage, ite_eq_right hzin]
    exact logGreenMajorant_nonneg hA hd hinterval hm hz

#print axioms finiteDenjoyGreen_le_logGreenMajorant

end Cantor.InverseSpectral.Realization.FiniteGapData
