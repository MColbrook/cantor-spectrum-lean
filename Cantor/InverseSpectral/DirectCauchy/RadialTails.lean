module

public import Cantor.InverseSpectral.DirectCauchy.QuadraticDecay
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Genuine integrable radial tails outside the compact carrier

The inverse-square decay at infinity and actual compact-annulus
continuity give a global C/(1+|z|²) bound on the two outer vertical strips.
Consequently their literal radial maximal values have an integrable
C/(1+x²) majorant. No stronger decay hypothesis is added to the class.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter MeasureTheory Metric Set
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem DenjoyHardyDifferential.exists_outer_strip_bound {K : Set ℝ} {F : ℂ→ℂ}
    (hK : IsCompact K) (hK01 : K⊆Icc (0:ℝ) 1) (hF : DenjoyHardyDifferential K F) :
    ∃C : ℝ,0<C ∧ ∀z : ℂ,z.re≤-1 ∨ 2≤z.re → ‖F z‖≤C/(1+‖z‖^2) := by
  obtain ⟨C,hC,hbd⟩ := hF.exists_quadratic_decay hK
  rw [hasBasis_cobounded_norm.eventually_iff] at hbd
  obtain ⟨R0,_,hR0⟩ := hbd
  let R : ℝ := max R0 1
  let S : Set ℂ := closedBall 0 R∩{z : ℂ|z.re≤-1 ∨ 2≤z.re}
  have hS : IsCompact S := (isCompact_closedBall (0:ℂ) R).inter_right
    ((isClosed_le Complex.continuous_re continuous_const).union
      (isClosed_le continuous_const Complex.continuous_re))
  have hnotK (z : ℂ) (hz : z.re≤-1 ∨ 2≤z.re) : z∈(realCarrier K)ᶜ := by
    intro hzin
    have hreal := hK01 hzin.2
    rcases hz with hz|hz <;> linarith [hreal.1,hreal.2]
  have hclosedCarrier : IsClosed (realCarrier K) := isClosed_realCarrier hK.isClosed
  have hc : ContinuousOn F S := hF.holomorphic.continuousOn.mono (fun z hz => hnotK z hz.2)
  obtain ⟨M0,hM0⟩ := (hS.image_of_continuousOn hc).isBounded.exists_norm_le
  let M : ℝ := max M0 0
  have hM : 0≤M := le_max_right _ _
  let B : ℝ := max (2*C) (M*(1+R^2))
  have hB : 0<B := lt_of_lt_of_le (by positivity : 0<2*C) (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro z hz
  have hden : 0<1+‖z‖^2 := by positivity
  by_cases hn : R≤‖z‖
  · have hn1 : 1≤‖z‖ := (le_max_right R0 1).trans hn
    have hzn : 0<‖z‖ := lt_of_lt_of_le zero_lt_one hn1
    have hval := hR0 ((le_max_left R0 1).trans hn)
    calc
      ‖F z‖≤C/‖z‖^2 := hval
      _ ≤ B/(1+‖z‖^2) := by
        apply (div_le_div_iff₀ (sq_pos_of_pos hzn) hden).mpr
        have hBbig : 2*C≤B := le_max_left _ _
        nlinarith [sq_nonneg (‖z‖-1),mul_le_mul_of_nonneg_right hBbig (sq_nonneg ‖z‖)]
  · have hzS : z∈S := ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using (le_of_not_ge hn),hz⟩
    have hval : ‖F z‖≤M := (hM0 _ ⟨z,hzS,rfl⟩).trans (le_max_left _ _)
    have hn0 : ‖z‖≤R := le_of_not_ge hn
    have hR : 0≤R := zero_le_one.trans (le_max_right _ _)
    have hBbig : M*(1+R^2)≤B := le_max_right _ _
    apply (le_div_iff₀ hden).mpr
    calc
      ‖F z‖*(1+‖z‖^2)≤M*(1+‖z‖^2) := mul_le_mul_of_nonneg_right hval hden.le
      _ ≤ M*(1+R^2) := by gcongr
      _ ≤ B := hBbig

theorem DenjoyHardyDifferential.exists_radial_tail_majorant {K : Set ℝ} {F : ℂ→ℂ}
    (hK : IsCompact K) (hK01 : K⊆Icc (0:ℝ) 1) (hF : DenjoyHardyDifferential K F) :
    ∃g : ℝ→ℝ,Integrable g ∧ (∀x : ℝ,0≤g x) ∧
      ∀x∉Ioo (-1:ℝ) 2,radialMaximal (fun z => ‖F z‖) x≤ENNReal.ofReal (g x) := by
  obtain ⟨C,hC,hbound⟩ := hF.exists_outer_strip_bound hK hK01
  let g : ℝ→ℝ := fun x => C/(1+x^2)
  have hg : Integrable g := by
    simpa only [g,div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul C
  refine ⟨g,hg,fun _ => by dsimp only [g];positivity,?_⟩
  intro x hx
  have hxsplit : x≤-1 ∨ 2≤x := by simpa only [mem_Ioo,not_and_or,not_lt] using hx
  apply iSup_le
  intro y
  apply iSup_le
  intro hy
  have hb := hbound ((x:ℂ)+(y:ℂ)*I) (by simpa using hxsplit)
  have hnorm : x^2≤‖(x:ℂ)+(y:ℂ)*I‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp
    nlinarith [sq_nonneg y]
  apply ENNReal.ofReal_le_ofReal
  exact hb.trans (div_le_div_of_nonneg_left hC.le (by positivity) (by linarith))

#print axioms DenjoyHardyDifferential.exists_outer_strip_bound
#print axioms DenjoyHardyDifferential.exists_radial_tail_majorant

end Cantor.InverseSpectral.DirectCauchy
