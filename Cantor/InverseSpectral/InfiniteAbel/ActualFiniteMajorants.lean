module

public import Cantor.InverseSpectral.InfiniteAbel.CompactBoundaryMass
public import Cantor.InverseSpectral.InfiniteAbel.KelvinKernelSquare
public import Cantor.InverseSpectral.DirectCauchy.DirichletBoundaryMass
public import Cantor.InverseSpectral.DirectCauchy.DirichletPuncturedMajorant
public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasurePoint

/-! # Constructed global harmonic majorants for the actual finite kernels

The genuine finite probability normalization gives boundary mass one.
Actual Dirichlet solutions and the proved punctured boundary maximum
principle construct global nonnegative harmonic majorants on the compact
Denjoy domain. Point/infinity harmonic measure comparison gives a bound
uniform over all finite products on each compact interior set.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem exists_actual_finite_kernel_harmonic_majorants {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) (theta : Divisors ℕ) :
    ∃U : ℕ→ℂ→ℝ,
      (∀n,HarmonicOnNhd (U n) (realCarrier (compactSpectrum E))ᶜ) ∧
      (∀n z,0≤U n z) ∧
      (∀n z,z∈(realCarrier (compactSpectrum E))ᶜ → d.sourceCompactSquare hE hmin hU n theta z≤U n z) ∧
      ∀S : Set ℂ,IsCompact S → S⊆(realCarrier (compactSpectrum E))ᶜ →
        ∃C : ℝ,0≤C ∧ ∀n z,z∈S → U n z≤C := by
  letI : Infinite (ComplementaryGap E) := Infinite.of_injective d.enumeration d.enumeration.injective
  choose nu hnu using (fun p=>exists_actual_original_compact_point_harmonic_measure
    d.enumeration d.original d.labels d.original_left d.original_right hE hmin hU
    d.densityConstant_pos d.densityConstant_le_one d.density p)
  have hmass (n : ℕ) : (∫t,d.compactBoundaryWeight hE hmin hU n theta t∂mu)≤1 :=
    (d.integral_compactBoundaryWeight_eq_one hE hmin hU hmu n theta).le
  obtain ⟨W,hW0,hWbound⟩ := exists_actual_original_dirichlet_family_of_boundary_mass
    hE hmin hU d.densityConstant_pos d.density hnu hmu
    (fun n=>d.compactBoundaryWeight hE hmin hU n theta)
    (fun n t=>d.compactBoundaryWeight_nonneg hE hmin hU n theta t) (by norm_num : (0 : ℝ)≤1) hmass
  refine ⟨fun n=>(W n).extension,fun n=>(W n).harmonic,hW0,?_,?_⟩
  · intro n
    obtain ⟨B,hB,hbound⟩ := d.exists_bound_sourceCompactSquare hE hmin hU n theta
    exact actual_original_bounded_subharmonic_le_dirichlet_away_zero hE hmin hU
      d.densityConstant_pos d.density mu hmu (W n)
      (d.subharmonicOn_sourceCompactSquare hE hmin hU n theta)
      (fun z _=>hbound z) (d.sourceCompactSquare_full_carrier_trace hE hmin hU n theta)
  · intro S hS hSK
    obtain ⟨C,hC,hbound⟩ := hWbound S hS hSK
    exact ⟨C,hC,fun n z hz=>(le_abs_self _).trans (hbound n z hz)⟩

#print axioms exists_actual_finite_kernel_harmonic_majorants

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
