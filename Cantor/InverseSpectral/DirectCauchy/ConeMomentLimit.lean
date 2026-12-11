module

public import Cantor.InverseSpectral.DirectCauchy.ConeMaximal

/-! # Actual monotone limits preserve uniform cone-moment bounds

Pointwise convergence inside the genuine upper half-plane determines
the supremum of the actual cone maximal functions. Monotonicity then
allows canonical monotone convergence of their literal power integrals.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Metric Set TauCeti UpperHalfPlane
open scoped Topology ENNReal

theorem coneMaximal_mono_on_upper {u v : ℂ→ℝ}
    (h : ∀z∈upperHalfPlaneSet,u z≤v z) (c : ℝ) : coneMaximal u c≤coneMaximal v c := by
  unfold coneMaximal
  apply iSup_le
  intro z
  apply iSup_le
  intro hz
  exact (ENNReal.ofReal_le_ofReal (h z hz.1)).trans
    (le_iSup_of_le z (le_iSup_of_le hz le_rfl))

theorem coneMaximal_eq_iSup_of_monotone_limit {u : ℕ→ℂ→ℝ} {v : ℂ→ℝ}
    (hmono : ∀z∈upperHalfPlaneSet,Monotone (fun n => u n z))
    (hlim : ∀z∈upperHalfPlaneSet,Tendsto (fun n => u n z) atTop (𝓝 (v z))) (c : ℝ) :
    coneMaximal v c=⨆n,coneMaximal (u n) c := by
  apply le_antisymm
  · unfold coneMaximal
    apply iSup_le
    intro z
    apply iSup_le
    intro hz
    apply le_of_tendsto (ENNReal.continuous_ofReal.tendsto (v z) |>.comp (hlim z hz.1))
    exact Eventually.of_forall (fun n =>
      le_iSup_of_le n (le_iSup_of_le z (le_iSup_of_le hz le_rfl)))
  · apply iSup_le
    intro n
    apply coneMaximal_mono_on_upper
    intro z hz
    exact ge_of_tendsto (hlim z hz)
      ((eventually_ge_atTop n).mono (fun m hnm => hmono z hz hnm))

theorem cone_moment_le_of_monotone_limit {u : ℕ→ℂ→ℝ} {v : ℂ→ℝ}
    (hmono : ∀z∈upperHalfPlaneSet,Monotone (fun n => u n z))
    (hlim : ∀z∈upperHalfPlaneSet,Tendsto (fun n => u n z) atTop (𝓝 (v z)))
    (K : Set ℝ) {P : ℝ} (hP : 0<P) {B : ℝ≥0∞}
    (hbound : ∀n,(∫⁻c in K,coneMaximal (u n) c^P)≤B) :
    (∫⁻c in K,coneMaximal v c^P)≤B := by
  have hm : Monotone (fun n c => coneMaximal (u n) c^P) := by
    intro m n hmn c
    exact ENNReal.rpow_le_rpow
      (coneMaximal_mono_on_upper (fun z hz => hmono z hz hmn) c) hP.le
  calc
    (∫⁻c in K,coneMaximal v c^P)=(∫⁻c in K,⨆n,coneMaximal (u n) c^P) := by
      apply lintegral_congr
      intro c
      rw [coneMaximal_eq_iSup_of_monotone_limit hmono hlim c,ENNReal.iSup_rpow_of_pos hP]
    _=⨆n,(∫⁻c in K,coneMaximal (u n) c^P) :=
      lintegral_iSup (fun n => (measurable_coneMaximal (u n)).pow_const P) hm
    _≤B := iSup_le hbound

#print axioms coneMaximal_mono_on_upper
#print axioms coneMaximal_eq_iSup_of_monotone_limit
#print axioms cone_moment_le_of_monotone_limit

end Cantor.InverseSpectral.DirectCauchy
