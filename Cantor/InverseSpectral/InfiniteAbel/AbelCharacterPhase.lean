module

public import Cantor.InverseSpectral.InfiniteAbel.GapHalfPeriodSeries

/-! # Literal equal Abel characters cancel the exact half-period phase

The integer lattice is used only after the winding has been divided by
two and combined with the rational sign. The exponential phase is then
one for genuinely equal coordinates of the constructed infinite Abel
map. No character-to-kernel implication is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex
open scoped Topology

theorem exp_two_pi_mul_I_sub_of_addCircle_eq {x y : ℝ}
    (h : (x : AddCircle (1 : ℝ))=(y : AddCircle (1 : ℝ))) :
    Complex.exp (2*Real.pi*I*((x-y : ℝ) : ℂ))=1 := by
  have hz : ((x-y : ℝ) : AddCircle (1 : ℝ))=0 := by rw [AddCircle.coe_sub,h,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  have hn' : (n : ℝ)=x-y := by simpa only [zsmul_eq_mul,mul_one] using hn
  rw [←hn']
  convert Complex.exp_int_mul_two_pi_mul_I n using 1 <;> push_cast <;> ring

#print axioms exp_two_pi_mul_I_sub_of_addCircle_eq

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem actual_abel_equal_half_period_phase (theta psi : Divisors ℕ) (k : ℕ) {r : ℝ}
    (hr : r∈(d.enumeration k).carrier)
    (heq : d.originalAbelMap hE hmin hU psi k=d.originalAbelMap hE hmin hU theta k) :
    Complex.exp (Real.pi*I*
      (((if gapNode (d.enumeration k).left (d.enumeration k).right (psi k)<r then (1 : ℝ) else 0)-
        (if gapNode (d.enumeration k).left (d.enumeration k).right (theta k)<r then (1 : ℝ) else 0) : ℝ) : ℂ)+
      2*Real.pi*I*(((∑'j,d.nodeGreenHalfPeriod hE hmin hU psi k r j)-
        (∑'j,d.nodeGreenHalfPeriod hE hmin hU theta k r j) : ℝ) : ℂ))=1 := by
  have htheta := d.nodeGreenHalfPeriod_sum_character hE hmin hU theta k hr
  have hpsi := d.nodeGreenHalfPeriod_sum_character hE hmin hU psi k hr
  have h := exp_two_pi_mul_I_sub_of_addCircle_eq (hpsi.trans (heq.trans htheta.symm))
  convert h using 1 <;> push_cast <;> ring

#print axioms actual_abel_equal_half_period_phase

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
