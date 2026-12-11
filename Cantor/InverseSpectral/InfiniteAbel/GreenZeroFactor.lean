module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenRegularPart
public import Cantor.InverseSpectral.InfiniteAbel.GreenAnalyticLift
public import Mathlib.Analysis.Analytic.Order

/-! # Genuine local simple zeros of complex Green factors

An actual harmonic logarithmic regular part constructs the local Green
factor (z-p) exp(L(z)). The zero and its nonzero derivative are proved,
and the modulus is exactly exp(-G) away from the pole. This supplies
actual local cancellation in the source kernel formula, with no supplied
analytic factor or zero-order assumption.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem exists_local_green_simple_zero {u G : ℂ→ℝ} {p : ℂ} (hu : HarmonicAt u p)
    (hreg : ∀z,z≠p → u z=G z+Real.log ‖z-p‖) :
    ∃r : ℝ,0<r ∧ ∃L B : ℂ→ℂ,
      AnalyticOnNhd ℂ L (ball p r) ∧ (∀z∈ball p r,(L z).re= -u z) ∧
      (∀z,B z=(z-p)*Complex.exp (L z)) ∧
      AnalyticOnNhd ℂ B (ball p r) ∧ B p=0 ∧ deriv B p≠0 ∧
      (∀z,B z=0 ↔ z=p) ∧
      (∀z∈ball p r,z≠p → ‖B z‖=Real.exp (-G z)) := by
  obtain ⟨r,hr,hru⟩ := Metric.eventually_nhds_iff_ball.mp hu.eventually
  have hU : HarmonicOnNhd (fun z=> -u z) (ball p r) := fun z hz=>(hru z hz).neg
  obtain ⟨L,hL,hRe⟩ := hU.exists_analyticOnNhd_ball_re_eq
  let B : ℂ→ℂ := fun z=>(z-p)*Complex.exp (L z)
  have hB : AnalyticOnNhd ℂ B (ball p r) := (analyticOnNhd_id.sub analyticOnNhd_const).mul hL.cexp
  have hderiv : HasDerivAt B (Complex.exp (L p)) p := by
    have h := ((hasDerivAt_id p).sub_const p).mul ((hL p (mem_ball_self hr)).differentiableAt.hasDerivAt.cexp)
    convert! h using 1 <;> simp only [B,id_eq,sub_self,zero_mul,one_mul,add_zero]
  refine ⟨r,hr,L,B,hL,hRe,fun _=>rfl,hB,by simp [B],?_,?_,?_⟩
  · rw [hderiv.deriv]
    exact Complex.exp_ne_zero _
  · intro z
    simp only [B,mul_eq_zero,Complex.exp_ne_zero,or_false,sub_eq_zero]
  · intro z hz hzp
    have hn : 0<‖z-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzp)
    have hRe' : (L z).re= -u z := hRe hz
    change ‖(z-p)*Complex.exp (L z)‖=Real.exp (-G z)
    rw [norm_mul,Complex.norm_exp,hRe',hreg z hzp]
    rw [neg_add,Real.exp_add,Real.exp_neg,Real.exp_neg,Real.exp_log hn]
    field_simp [ne_of_gt hn]

theorem exists_actual_original_green_simple_zero {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
    (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
    (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
    (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    {kappa p : ℝ} (hk : 0<kappa) (hden : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1))
    (hp : (p : ℂ)∈(realCarrier E)ᶜ) :
    ∃r : ℝ,0<r ∧ ∃L B : ℂ→ℂ,
      AnalyticOnNhd ℂ L (ball (p : ℂ) r) ∧
      (∀z∈ball (p : ℂ) r,(L z).re= -originalGreenRegularPart D p z) ∧
      (∀z,B z=(z-(p : ℂ))*Complex.exp (L z)) ∧
      AnalyticOnNhd ℂ B (ball (p : ℂ) r) ∧ B p=0 ∧ deriv B p≠0 ∧
      (∀z,B z=0 ↔ z=(p : ℂ)) ∧
      (∀z∈ball (p : ℂ) r,z≠(p : ℂ) → ‖B z‖=Real.exp (-originalDenjoyGreen D p z)) := by
  have hR := harmonicOnNhd_originalGreenRegularPart enum D labels ha hb hE hmin hU hk hden hp
  exact exists_local_green_simple_zero (hR _ hp) (fun z hz=>originalGreenRegularPart_of_ne D p hz)

#print axioms exists_local_green_simple_zero
#print axioms exists_actual_original_green_simple_zero

end Cantor.InverseSpectral.InfiniteAbel
