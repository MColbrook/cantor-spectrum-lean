module

public import Cantor.InverseSpectral.DirectCauchy.RadialTails

/-! # Infinity tails from the actual minimal analytic hypotheses

These proofs adapt the checked QuadraticDecay and RadialTails proofs
by AI agent /root/cover_asymptotics, reusing their canonical Mathlib
removable-singularity, derivative, compactness and integral arguments.
Only actual holomorphy off the compact carrier and z*F(z) tending to
zero are inputs. No full-half-plane trace, Hardy membership or
boundary-majorant condition is introduced through a stronger class.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter MeasureTheory Metric Set
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem exists_compact_carrier_quadratic_decay {K : Set ℝ} {F : ℂ→ℂ}
    (hK : IsCompact K) (hhol : DifferentiableOn ℂ F (realCarrier K)ᶜ)
    (hzero : Tendsto (fun z : ℂ => z*F z) (cobounded ℂ) (𝓝 0)) :
    ∃C : ℝ,0<C ∧ ∀ᶠz : ℂ in cobounded ℂ,‖F z‖≤C/‖z‖^2 := by
  have hcarrier : IsCompact (realCarrier K) := by
    have heq : realCarrier K=Complex.ofReal '' K := by
      ext z
      constructor
      · intro hz
        exact ⟨z.re,hz.2,Complex.ext (by simp) (by simpa using hz.1.symm)⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨by simp,hx⟩
    rw [heq]
    exact hK.image Complex.continuous_ofReal
  apply exists_quadratic_decay_of_holomorphic_at_infinity _ hzero
  obtain ⟨R,hR⟩ := hcarrier.isBounded.exists_norm_le
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop R] with z hzR
  have hz : z∈(realCarrier K)ᶜ := fun hzin => not_lt_of_ge (hR z hzin) hzR
  exact (hhol z hz).differentiableAt
    ((hcarrier.isClosed.isOpen_compl).mem_nhds hz)


theorem exists_compact_carrier_outer_strip_bound {K : Set ℝ} {F : ℂ→ℂ}
    (hK : IsCompact K) (hK01 : K⊆Icc (0:ℝ) 1) (hhol : DifferentiableOn ℂ F (realCarrier K)ᶜ)
    (hzero : Tendsto (fun z : ℂ => z*F z) (cobounded ℂ) (𝓝 0)) :
    ∃C : ℝ,0<C ∧ ∀z : ℂ,z.re≤-1 ∨ 2≤z.re → ‖F z‖≤C/(1+‖z‖^2) := by
  obtain ⟨C,hC,hbd⟩ := exists_compact_carrier_quadratic_decay hK hhol hzero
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
  have hc : ContinuousOn F S := hhol.continuousOn.mono (fun z hz => hnotK z hz.2)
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

theorem exists_compact_carrier_radial_tail_majorant {K : Set ℝ} {F : ℂ→ℂ}
    (hK : IsCompact K) (hK01 : K⊆Icc (0:ℝ) 1) (hhol : DifferentiableOn ℂ F (realCarrier K)ᶜ)
    (hzero : Tendsto (fun z : ℂ => z*F z) (cobounded ℂ) (𝓝 0)) :
    ∃g : ℝ→ℝ,Integrable g ∧ (∀x : ℝ,0≤g x) ∧
      ∀x∉Ioo (-1:ℝ) 2,radialMaximal (fun z => ‖F z‖) x≤ENNReal.ofReal (g x) := by
  obtain ⟨C,hC,hbound⟩ := exists_compact_carrier_outer_strip_bound hK hK01 hhol hzero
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


#print axioms exists_compact_carrier_quadratic_decay
#print axioms exists_compact_carrier_outer_strip_bound
#print axioms exists_compact_carrier_radial_tail_majorant

end Cantor.InverseSpectral.DirectCauchy

