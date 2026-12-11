module

public import Cantor.InverseSpectral.InfiniteAbel.MartinBoundaryModulus

/-! # Actual moving finite coordinates inherit their boundary modulus from Martin convergence

Only actual finite gap data and convergence of the selected two endpoints
are used. Their genuine Martin functions' closed-plane local-uniform
convergence gives a common separator and then the original spectral step
modulus. No density or inclusion of the varying finite spectra is required.
The convergence premise for the actual corrected Martin functions remains
a concrete geometric obligation of the application.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.Operators Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem finite_coordinate_eventual_boundary_modulus {E : Set ℝ} (g : ComplementaryGap E)
    {N : ℕ → ℕ} (D : ∀ n, FiniteGapData (N n)) (j : ∀ n, Fin (N n))
    (ha : Tendsto (fun n => (D n).left (j n)) atTop (𝓝 g.left))
    (hb : Tendsto (fun n => (D n).right (j n)) atTop (𝓝 g.right))
    {M : ℂ → ℝ} (hMc : Continuous M)
    (hMconv : TendstoLocallyUniformly (fun n => (D n).finiteMartin) M atTop)
    (hMzero : ∀ x ∈ realCarrier E, M x = 0)
    {c : ℝ} (hc : c ∈ g.carrier) (hpos : 0 < M (c : ℂ)) :
    ∀ x ∈ realCarrier E, ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
      ∀ᶠ n in atTop, ∀ z : ℂ, dist z x ≤ delta →
        |(D n).normalizedHarmonicCoordinate (j n) z - if g.right ≤ x.re then 1 else 0| < epsilon := by
  have hfree : ∀ z, freeMartin z ≤ M z := by
    intro z
    exact ge_of_tendsto ((tendstoLocallyUniformlyOn_univ.mpr hMconv).tendsto_at (mem_univ z))
      (Eventually.of_forall (fun n => (D n).freeMartin_le_finiteMartin z))
  obtain ⟨C, hC, hline⟩ := eventually_uniform_vertical_martin_separator hMc hfree
    (fun n z => (D n).freeMartin_le_finiteMartin z) hMconv hpos
  have hgap : ∀ᶠ n in atTop, c ∈ Ioo ((D n).left (j n)) ((D n).right (j n)) := by
    filter_upwards [(tendsto_order.mp ha).2 c hc.1, (tendsto_order.mp hb).1 c hc.2] with n hn hn'
    exact ⟨hn, hn'⟩
  have hcomp : ∀ᶠ n in atTop,
      (∀ z : ℂ, z.re < c → (D n).normalizedHarmonicCoordinate (j n) z ≤ C * (D n).finiteMartin z) ∧
        (∀ z : ℂ, c < z.re → 1 - (D n).normalizedHarmonicCoordinate (j n) z ≤ C * (D n).finiteMartin z) := by
    filter_upwards [hgap, hline] with n hn hn'
    exact (D n).normalizedHarmonicCoordinate_le_martin_separator (j n) hn hC.le hn'
  intro x hx
  have hxc : x.re ≠ c := fun heq => g.not_mem hc (heq ▸ hx.2)
  have hstep : (c < x.re) ↔ (g.right ≤ x.re) := by
    constructor
    · intro hxr
      by_contra hbad
      exact g.not_mem ⟨hc.1.trans hxr, lt_of_not_ge hbad⟩ hx.2
    · intro hxr
      exact hc.2.trans_le hxr
  simpa only [hstep] using eventual_coordinate_modulus_of_martin_comparison hC.le
    (fun n z => (D n).normalizedHarmonicCoordinate_mem_Icc (j n) z) hcomp hxc
    (eventual_zero_modulus_of_martin_convergence hMc hMconv (hMzero x hx))

#print axioms finite_coordinate_eventual_boundary_modulus

end Cantor.InverseSpectral.InfiniteAbel
