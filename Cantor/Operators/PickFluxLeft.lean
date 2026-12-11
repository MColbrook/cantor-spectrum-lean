module

public import Cantor.Operators.PickFlux

/-!
# Actual left-half-line L² control from the Schrödinger Pick flux

This is the matching left-tail statement for the second Weyl branch. The
same genuine flux identity is integrated from a negative endpoint to zero.
No symmetry, kernel identification, or inverse-spectral assumption is used.
-/

@[expose] public noncomputable section

namespace Cantor.Operators

open MeasureTheory Set Filter
open scoped Topology ENNReal

theorem integral_norm_sq_le_neg_pickFlux {psi dpsi : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hpsi : ∀ x, HasDerivAt psi (dpsi x) x)
    (hdpsi : ∀ x, HasDerivAt dpsi (((q x:ℂ)-z)*psi x) x)
    (hz : 0 < z.im) (hflux : ∀ x, x ≤ 0 → pickFlux psi dpsi x ≤ 0)
    {R : ℝ} (hR : R ≤ 0) :
    (∫ x in R..(0:ℝ), ‖psi x‖^2) ≤ -pickFlux psi dpsi 0/z.im := by
  have h := pickFlux_interval_identity hpsi hdpsi R 0
  have hpos := hflux R hR
  apply (le_div_iff₀ hz).mpr
  nlinarith

theorem integrableOn_norm_sq_Iic_of_pickFlux {psi dpsi : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hpsi : ∀ x, HasDerivAt psi (dpsi x) x)
    (hdpsi : ∀ x, HasDerivAt dpsi (((q x:ℂ)-z)*psi x) x)
    (hz : 0 < z.im) (hflux : ∀ x, x ≤ 0 → pickFlux psi dpsi x ≤ 0) :
    IntegrableOn (fun x => ‖psi x‖^2) (Iic 0) := by
  have hc : Continuous psi := continuous_iff_continuousAt.mpr fun x => (hpsi x).continuousAt
  apply integrableOn_Iic_of_intervalIntegral_norm_bounded
    (a := fun n : ℕ => -(n:ℝ)) (-pickFlux psi dpsi 0/z.im) 0
    (fun n => (hc.norm.pow 2).integrableOn_Ioc)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  apply Eventually.of_forall
  intro n
  have heq : (fun x : ℝ => ‖‖psi x‖^2‖) = fun x => ‖psi x‖^2 :=
    funext fun x => Real.norm_of_nonneg (sq_nonneg _)
  change (∫ x in -(n:ℝ)..(0:ℝ), ‖‖psi x‖^2‖) ≤ -pickFlux psi dpsi 0/z.im
  rw [heq]
  exact integral_norm_sq_le_neg_pickFlux hpsi hdpsi hz hflux
    (neg_nonpos.mpr (Nat.cast_nonneg n))

theorem integral_Iic_norm_sq_le_neg_pickFlux {psi dpsi : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hpsi : ∀ x, HasDerivAt psi (dpsi x) x)
    (hdpsi : ∀ x, HasDerivAt dpsi (((q x:ℂ)-z)*psi x) x)
    (hz : 0 < z.im) (hflux : ∀ x, x ≤ 0 → pickFlux psi dpsi x ≤ 0) :
    (∫ x in Iic (0:ℝ), ‖psi x‖^2) ≤ -pickFlux psi dpsi 0/z.im := by
  have hint := integrableOn_norm_sq_Iic_of_pickFlux hpsi hdpsi hz hflux
  have hlim := intervalIntegral_tendsto_integral_Iic 0 hint
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => -(n:ℝ)) atTop atBot)
  exact le_of_tendsto hlim (Eventually.of_forall fun n =>
    integral_norm_sq_le_neg_pickFlux hpsi hdpsi hz hflux
      (neg_nonpos.mpr (Nat.cast_nonneg n)))

theorem memLp_Iic_of_pickFlux {psi dpsi : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hpsi : ∀ x, HasDerivAt psi (dpsi x) x)
    (hdpsi : ∀ x, HasDerivAt dpsi (((q x:ℂ)-z)*psi x) x)
    (hz : 0 < z.im) (hflux : ∀ x, x ≤ 0 → pickFlux psi dpsi x ≤ 0) :
    MemLp psi 2 (volume.restrict (Iic 0)) := by
  have hc : Continuous psi := continuous_iff_continuousAt.mpr fun x => (hpsi x).continuousAt
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    (integrableOn_norm_sq_Iic_of_pickFlux hpsi hdpsi hz hflux)

theorem memLp_Iic_of_negative_pick_logarithmic
    {psi dpsi m : ℝ → ℂ} {q : ℝ → ℝ} {z : ℂ}
    (hpsi : ∀ x, HasDerivAt psi (dpsi x) x)
    (hdpsi : ∀ x, HasDerivAt dpsi (((q x:ℂ)-z)*psi x) x)
    (hz : 0 < z.im) (hlog : ∀ x, x ≤ 0 → dpsi x=m x*psi x)
    (hm : ∀ x, x ≤ 0 → (m x).im ≤ 0) :
    MemLp psi 2 (volume.restrict (Iic 0)) ∧
      (∫ x in Iic (0:ℝ), ‖psi x‖^2) ≤ -pickFlux psi dpsi 0/z.im := by
  have hflux (x : ℝ) (hx : x ≤ 0) : pickFlux psi dpsi x ≤ 0 := by
    rw [pickFlux_eq_logarithmic (hlog x hx)]
    exact mul_nonpos_of_nonpos_of_nonneg (hm x hx) (sq_nonneg _)
  exact ⟨memLp_Iic_of_pickFlux hpsi hdpsi hz hflux,
    integral_Iic_norm_sq_le_neg_pickFlux hpsi hdpsi hz hflux⟩

end Cantor.Operators

#print axioms Cantor.Operators.integral_norm_sq_le_neg_pickFlux
#print axioms Cantor.Operators.integral_Iic_norm_sq_le_neg_pickFlux
#print axioms Cantor.Operators.memLp_Iic_of_pickFlux
#print axioms Cantor.Operators.memLp_Iic_of_negative_pick_logarithmic
