module

public import Cantor.InverseSpectral.DirectCauchy.DenjoyClass
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Actual same-exponent harmonic majorants after finite pole cancellation

Continuity bounds the removed-pole neighborhoods on a compact set.
Outside it, the proved multiplicative comparison with the base function
transfers its actual harmonic majorant. The exponent is unchanged; the
finite-dependent constant is constructed, not assumed uniform.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology

theorem scalar_power_majorant_of_compact_exception_control {Omega S : Set ℂ}
    (hO : IsOpen Omega) (hS : IsCompact S) (hSO : S⊆Omega)
    {u : ℂ→ℝ} (hu : ContinuousOn u Omega) (hu0 : ∀z,0≤u z)
    {F : ℂ→ℂ} {alpha : ℝ} (ha : 0<alpha) {H : ℂ→ℝ}
    (hH : HarmonicOnNhd H Omega) (hH0 : ∀z∈Omega,0≤H z)
    (hBase : ∀z∈Omega,‖F z‖^alpha≤H z)
    (hControl : ∀delta : ℝ,0<delta → ∃M : ℝ,0≤M ∧
      ∀z∈Omega,(∀p∈S,delta≤dist z p) → u z≤M*‖F z‖) :
    ∃V : ℂ→ℝ,HarmonicOnNhd V Omega ∧ (∀z∈Omega,0≤V z) ∧
      ∀z∈Omega,u z^alpha≤V z := by
  obtain ⟨delta,hd,hSub⟩ := hS.exists_cthickening_subset_open hO hSO
  have hQ : IsCompact (cthickening delta S) := hS.cthickening
  obtain ⟨B,hBound⟩ := hQ.exists_bound_of_continuousOn (hu.mono hSub)
  obtain ⟨M,hM,hExt⟩ := hControl delta hd
  let C : ℝ := max ((max B 0)^alpha) (M^alpha)
  have hC0 : 0≤C := (Real.rpow_nonneg (le_max_right _ _) _).trans (le_max_left _ _)
  let V : ℂ→ℝ := fun z=>C*(1+H z)
  have hV : HarmonicOnNhd V Omega := by
    convert! ((harmonicOnNhd_const (1 : ℝ)).add hH).const_smul (c := C) using 1
  refine ⟨V,hV,fun z hz=>mul_nonneg hC0 (by linarith [hH0 z hz]),?_⟩
  intro z hz
  by_cases hzQ : z∈cthickening delta S
  · have hB : u z≤max B 0 := by
      have h := (le_abs_self (u z)).trans (by simpa only [Real.norm_eq_abs] using hBound z hzQ)
      exact h.trans (le_max_left _ _)
    have hPower := Real.rpow_le_rpow (hu0 z) hB ha.le
    have hBC : (max B 0)^alpha≤C := le_max_left _ _
    have hCH : C≤V z := by
      change C≤C*(1+H z)
      nlinarith [mul_nonneg hC0 (hH0 z hz)]
    exact hPower.trans (hBC.trans hCH)
  · have hDist : ∀p∈S,delta≤dist z p := by
      intro p hp
      apply le_of_not_gt
      intro hn
      exact hzQ (mem_cthickening_of_dist_le z p delta S hp hn.le)
    have hPower := Real.rpow_le_rpow (hu0 z) (hExt z hz hDist) ha.le
    rw [Real.mul_rpow hM (norm_nonneg _)] at hPower
    calc
      u z^alpha≤M^alpha*‖F z‖^alpha := hPower
      _≤M^alpha*H z := mul_le_mul_of_nonneg_left (hBase z hz) (Real.rpow_nonneg hM _)
      _≤C*H z := mul_le_mul_of_nonneg_right (le_max_right _ _) (hH0 z hz)
      _≤V z := by change _≤C*(1+H z);nlinarith [hC0]

#print axioms scalar_power_majorant_of_compact_exception_control

end Cantor.InverseSpectral.InfiniteAbel
