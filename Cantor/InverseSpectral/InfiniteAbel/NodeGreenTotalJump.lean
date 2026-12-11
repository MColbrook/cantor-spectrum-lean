module

public import Cantor.InverseSpectral.InfiniteAbel.NodeGreenSlitSeries
public import Cantor.InverseSpectral.InfiniteAbel.GapHalfPeriodSeries

/-! # Exact summed half-jump of the actual signed Green logarithm

The full one-sided limits and actual summability justify subtraction
and infinite summation. The resulting half-jump is precisely 2πi times
the convergent real Green half-period series.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter Metric MeasureTheory Set TauCeti UpperHalfPlane
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem exists_actual_nodeGreenLog_half_jump (theta : Divisors ℕ) (k : ℕ) {r : ℝ}
    (hr : r∈(d.enumeration k).carrier)
    (hown : gapNode (d.enumeration k).left (d.enumeration k).right (theta k)≠r) :
    ∃a b : ℂ,
      Tendsto (d.nodeGreenLog hE hmin hU theta) (𝓝[upperHalfPlaneSet] (r : ℂ)) (𝓝 a) ∧
      Tendsto (d.nodeGreenLog hE hmin hU theta) (𝓝[{z : ℂ|z.im<0}] (r : ℂ)) (𝓝 b) ∧
      (b-a)/2=2*Real.pi*I*((∑'j,d.nodeGreenHalfPeriod hE hmin hU theta k r j : ℝ) : ℂ) := by
  obtain ⟨a,b,ha,hb,hplus,hminus,hperiod⟩ := d.exists_actual_nodeGreenLog_full_slit_limits hE hmin hU theta k hr hown
  have hterm (j : ℕ) : b j-a j=(4*Real.pi*I)*
      (d.nodeGreenHalfPeriod hE hmin hU theta k r j : ℂ) := by
    rw [hperiod]
    dsimp only [nodeGreenHalfPeriod]
    by_cases hs : 0≤(theta j).sin <;>
      simp only [divisorSheetSign,realDivisorSheetSign,hs,ite_true,ite_false] <;>
      push_cast <;> ring
  refine ⟨∑'j,a j,∑'j,b j,hplus,hminus,?_⟩
  rw [←hb.tsum_sub ha]
  simp_rw [hterm]
  rw [tsum_mul_left,←Complex.ofReal_tsum]
  ring

#print axioms exists_actual_nodeGreenLog_half_jump

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
