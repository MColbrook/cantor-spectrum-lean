module

public import Cantor.InverseSpectral.Comb.FiniteEndpointBudget
public import Cantor.Operators.CompactCauchyTail
public import Cantor.InverseSpectral.Realization.FiniteCombMapping

/-! # Actual uniform inverse bounds from physical endpoint and gap budgets

The genuine finite Pick measure has both compact support and the actual
physical mass bound. Outside one common support disk its Cauchy transform
is uniformly bounded. This proves an explicit bound for every genuine
inverse value, including points arbitrarily close to a slit side.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set Complex Filter Metric Function TauCeti UpperHalfPlane MeasureTheory
open Cantor.Operators
open scoped Topology BigOperators

variable {N : ℕ} (D : FiniteGapData N) {G : ℝ}

theorem exists_actual_compact_pick_budget_measure
    (hG : (∑ j : Fin N, (D.right j-D.left j)) ≤ G) :
    ∃ mu : Measure ℝ, IsFiniteMeasure mu ∧
      mu (Icc (-D.pickSupportRadius) D.pickSupportRadius)ᶜ = 0 ∧
      mu.real univ ≤ G/2 ∧
      ∀ z ∈ upperHalfPlaneSet, D.finitePickLift z = z+resolventTransform mu z := by
  obtain ⟨mu,hmu,hs,hrep⟩ := D.exists_finitePickLift_exact_compact_representation
  letI : IsFiniteMeasure mu := hmu
  have hr : ∀ z ∈ upperHalfPlaneSet,
      D.finitePickLift z = (0:ℂ)+(1:ℂ)*z+resolventTransform mu z := by simpa using hrep
  have hmass := (D.finitePickLift_coefficients_of_representation hr).2
  refine ⟨mu,hmu,hs,?_,hrep⟩
  rw [hmass]
  exact ((neg_le_abs _).trans D.abs_criticalFirstMoment_le).trans
    (div_le_div_of_nonneg_right hG (by norm_num))

theorem norm_pick_input_le_of_support_budget
    (hG : (∑ j : Fin N, (D.right j-D.left j)) ≤ G)
    {S : ℝ} (hS : D.pickSupportRadius ≤ S) {w : ℂ} (hw : 0 < w.im) :
    ‖w‖ ≤ S+1+‖D.finitePickLift w‖+G/2 := by
  have hG0 : 0 ≤ G := (Finset.sum_nonneg
    (fun j _ => (sub_pos.mpr (D.width_pos j)).le)).trans hG
  have hS0 : 0 < S := D.pickSupportRadius_pos.trans_le hS
  by_cases hsmall : ‖w‖ ≤ S+1
  · linarith [norm_nonneg (D.finitePickLift w)]
  obtain ⟨mu,hmu,hs,hmass,hrep⟩ := D.exists_actual_compact_pick_budget_measure hG
  letI : IsFiniteMeasure mu := hmu
  have hfar : D.pickSupportRadius < ‖w‖ := by linarith
  have hn := norm_resolventTransform_le_compact_support mu D.pickSupportRadius_pos.le hs hfar
  have hden : 1 ≤ ‖w‖-D.pickSupportRadius := by linarith
  have hi : (‖w‖-D.pickSupportRadius)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hden
  have hnorm : ‖resolventTransform mu w‖ ≤ G/2 := by
    calc
      _ ≤ (‖w‖-D.pickSupportRadius)⁻¹*mu.real univ := hn
      _ ≤ 1*mu.real univ := mul_le_mul_of_nonneg_right hi measureReal_nonneg
      _ ≤ G/2 := by simpa using hmass
  have ht := norm_add_le (D.finitePickLift w) (-resolventTransform mu w)
  have heq : D.finitePickLift w + -resolventTransform mu w = w := by
    rw [hrep w hw]
    ring
  rw [heq,norm_neg] at ht
  linarith

theorem norm_spectral_input_le_of_support_budget
    (hG : (∑ j : Fin N, (D.right j-D.left j)) ≤ G)
    {S : ℝ} (hS : D.pickSupportRadius ≤ S) {z : ℂ} (hz : 0 < z.im) :
    ‖z‖ ≤ (S+1+‖D.finiteQuasimomentumExtension z‖+G/2)^2 := by
  let w := spectralPrincipalRoot z
  have hw := (spectralPrincipalRoot_re_im_pos hz).2
  have hroot := D.norm_pick_input_le_of_support_budget hG hS hw
  have heq : D.finitePickLift w = D.finiteQuasimomentumExtension z := by
    rw [finitePickLift_spectralPrincipalRoot D hz,D.finiteQuasimomentumExtension_eq hz]
  rw [heq] at hroot
  have hsq : ‖w‖^2 = ‖z‖ := by
    rw [← norm_pow,spectralPrincipalRoot_sq (by intro h; simp [h] at hz)]
  have hp := mul_nonneg (sub_nonneg.mpr hroot) (add_nonneg (hroot.trans' (norm_nonneg w)) (norm_nonneg w))
  nlinarith [norm_nonneg w]

theorem norm_actual_inverse_le_of_support_budget
    (hG : (∑ j : Fin N, (D.right j-D.left j)) ≤ G)
    {S : ℝ} (hS : D.pickSupportRadius ≤ S) {w : ℂ} (hw : w ∈ D.finiteCombData.domain) :
    ‖invFunOn D.finiteQuasimomentumExtension upperHalfPlaneSet w‖ ≤
      (S+1+‖w‖+G/2)^2 := by
  have hz := D.finiteQuasimomentumExtension_bijOn.surjOn.mapsTo_invFunOn hw
  have h := D.norm_spectral_input_le_of_support_budget hG hS hz
  rwa [D.finiteQuasimomentumExtension_bijOn.surjOn.rightInvOn_invFunOn hw] at h

#print axioms exists_actual_compact_pick_budget_measure
#print axioms norm_pick_input_le_of_support_budget
#print axioms norm_spectral_input_le_of_support_budget
#print axioms norm_actual_inverse_le_of_support_budget

end Cantor.InverseSpectral.Realization.FiniteGapData
