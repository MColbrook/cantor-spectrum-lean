module

public import Cantor.InverseSpectral.InfiniteAbel.KernelModulusLimit
public import Cantor.InverseSpectral.InfiniteAbel.ActualFiniteMajorants
public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.HarmonicMajorantLimit

/-! # A constructed harmonic majorant on the whole compact Denjoy domain

Actual finite boundary masses supply locally bounded Dirichlet majorants.
The actual finite modulus limits, including real gaps and possible zeros,
then pass through genuine harmonic compactness. This is a global harmonic
majorant of the limiting modulus; no single-valued global kernel branch
or character cancellation is asserted here.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy Cantor.InverseSpectral.DirectCauchy.CauchyTransform
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

def sourceCompactSquareLimit (theta : Divisors ℕ) (w : ℂ) : ℝ :=
  d.sourceSquareLimit hE hmin hU theta (kelvinCoordinate w)

theorem tendsto_sourceCompactSquare_on_resolvent
    (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    (theta : Divisors ℕ) {w : ℂ} (hw : w∈(realCarrier (compactSpectrum E))ᶜ) :
    Tendsto (fun n=>d.sourceCompactSquare hE hmin hU n theta w) atTop
      (𝓝 (d.sourceCompactSquareLimit hE hmin hU theta w)) := by
  have hw0 : w≠0 := by
    intro heq
    apply hw
    rw [heq]
    exact ⟨by simp,Or.inl rfl⟩
  have hTE : kelvinCoordinate w∈(realCarrier E)ᶜ := by
    intro h
    exact hw ((mem_compactCarrier_iff_kelvinCoordinate hw0).mpr h)
  exact d.tendsto_sourceFiniteSquare_on_resolvent hE hmin hU hgap theta hTE

theorem exists_actual_global_source_modulus_majorant
    (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) (theta : Divisors ℕ) :
    ∃V : ℂ→ℝ,HarmonicOnNhd V (realCarrier (compactSpectrum E))ᶜ ∧
      (∀w∈(realCarrier (compactSpectrum E))ᶜ,0≤V w) ∧
      ∀w∈(realCarrier (compactSpectrum E))ᶜ,
        d.sourceCompactSquareLimit hE hmin hU theta w≤V w := by
  obtain ⟨U,hUH,hU0,hUmaj,hUbound⟩ := d.exists_actual_finite_kernel_harmonic_majorants hE hmin hU hmu theta
  have ho : IsOpen (realCarrier (compactSpectrum E))ᶜ :=
    (isClosed_realCarrier (isClosed_compactSpectrum hE hmin)).isOpen_compl
  exact exists_actual_harmonic_majorant_of_pointwise_limit ho hUH (fun n z _=>hU0 n z)
    (fun S hS hSK=>by
      obtain ⟨C,hC,hb⟩ := hUbound S hS hSK
      exact ⟨C,hb⟩)
    (fun z hz=>d.tendsto_sourceCompactSquare_on_resolvent hE hmin hU hgap theta hz) hUmaj

#print axioms tendsto_sourceCompactSquare_on_resolvent
#print axioms exists_actual_global_source_modulus_majorant

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
