module

public import Cantor.InverseSpectral.HomogeneousPW.PerronLocalLower

/-! # A universal actual Perron lower bound on critical-point circles

The constant is chosen before the finite gap data, homogeneity parameter
or number of gaps. All sufficiently large bounded Denjoy domains satisfy
the bound on the entire closed ball of radius half the actual gap distance.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology
open Cantor.InverseSpectral.Realization
open scoped Topology BigOperators

theorem exists_perron_circle_lower_constant :
    ∃a : ℝ,0<a ∧ ∀ (N : ℕ) (D : FiniteGapData N) (j : Fin N) (A : Set ℝ),
      (frontier A).Finite →
      A⊆D.finiteBands∩doubledInterval D.criticalRoot D.criticalRadius j →
      ∀kappa : ℝ,0<kappa → kappa*D.criticalRadius j/2≤volume.real A →
      ∃R0 : ℝ,0<R0 ∧ ∀R : ℝ,R0≤R →
        ∀z∈closedBall (D.criticalRoot j:ℂ) (D.criticalRadius j/2),
          a*kappa≤D.boundedDenjoyPerron R A z := by
  obtain ⟨C,hC,hcomp⟩ := exists_box_harnack_constant (r:=1/2) (by norm_num) (by norm_num)
  refine ⟨(40*Real.pi*C)⁻¹,by positivity,?_⟩
  intro N D j A hfront hsub kappa hkappa hmass
  obtain ⟨R1,hR1,hpoint⟩ := D.exists_large_radius_perron_critical_lower j hfront hsub hkappa hmass
  let R0 := max R1 (|D.criticalRoot j|+3*D.criticalRadius j+1)
  refine ⟨R0,hR1.trans_le (le_max_left _ _),?_⟩
  intro R hR z hz
  have hRbig : |D.criticalRoot j|+3*D.criticalRadius j<R := by
    have := (le_max_right R1 (|D.criticalRoot j|+3*D.criticalRadius j+1)).trans hR
    linarith
  have hbox := D.critical_gapBox_subset_boundedDenjoyDomain j hRbig
  have hhc := hcomp _ _ (D.criticalRadius_pos j) _ ((D.boundedDenjoyPerron_harmonic R A).mono hbox)
    (fun w hw=>D.boundedDenjoyPerron_nonneg R A (subset_closure (hbox hw))) z
    (by simpa only [div_eq_mul_inv,one_mul] using hz)
  have hval : kappa/(40*Real.pi)≤C*D.boundedDenjoyPerron R A z :=
    (hpoint R ((le_max_left _ _).trans hR)).trans hhc
  have hgoal : kappa/(40*Real.pi*C)≤D.boundedDenjoyPerron R A z := by
    rw [div_mul_eq_div_div,div_le_iff₀ hC]
    simpa only [mul_comm] using hval
  simpa only [div_eq_mul_inv,mul_comm] using hgoal

#print axioms exists_perron_circle_lower_constant

end Cantor.InverseSpectral.HomogeneousPW
