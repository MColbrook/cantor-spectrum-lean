module

public import Cantor.Operators.Spectrum
public import Mathlib.Topology.Order.Basic

/-!
# Approximate eigenvectors for the genuine continuum resolvent definition

The argument uses the bounded two-sided inverse in the actual operator
spectrum definition. It does not replace that spectrum by approximate
eigenvectors as a definition, or assume a Weyl criterion as an axiom.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Filter Cantor.Operators
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem resolvent_domain_norm_le {A : H →ₗ.[ℂ] H} {z : ℂ} {R : H →L[ℂ] H}
    (hR : IsResolventAt A z R) (u : A.domain) :
    ‖(u:H)‖ ≤ ‖R‖*‖z • (u:H)-A u‖ := by
  have h := R.le_opNorm (z • (u:H)-A u)
  rwa [hR.apply_smul_sub u] at h

theorem mem_complexSpectrum_of_normalized_approximate_eigenvectors
    {A : H →ₗ.[ℂ] H} {z : ℂ} (u : ℕ → A.domain)
    (hnorm : ∀ n, ‖(u n:H)‖=1)
    (hresidual : Tendsto (fun n => ‖z • (u n:H)-A (u n)‖) atTop (𝓝 0)) :
    z ∈ complexSpectrum A := by
  rintro ⟨R,hR⟩
  have hbound : ∀ n, (1:ℝ) ≤ ‖R‖*‖z • (u n:H)-A (u n)‖ := by
    intro n
    simpa only [hnorm n] using resolvent_domain_norm_le hR (u n)
  have hlimit : Tendsto (fun n => ‖R‖*‖z • (u n:H)-A (u n)‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hresidual
  obtain ⟨n,hn⟩ := (hlimit.eventually_lt_const (by norm_num : (0:ℝ)<1)).exists
  exact (not_lt_of_ge (hbound n)) hn

theorem mem_complexSpectrum_of_relative_approximate_eigenvectors
    {A : H →ₗ.[ℂ] H} {z : ℂ} (u : ℕ → A.domain)
    (hnorm : ∀ n, 0 < ‖(u n:H)‖)
    (hresidual : Tendsto (fun n => ‖z • (u n:H)-A (u n)‖/‖(u n:H)‖) atTop (𝓝 0)) :
    z ∈ complexSpectrum A := by
  rintro ⟨R,hR⟩
  have hbound : ∀ n, (1:ℝ) ≤ ‖R‖*(‖z • (u n:H)-A (u n)‖/‖(u n:H)‖) := by
    intro n
    have h := div_le_div_of_nonneg_right (resolvent_domain_norm_le hR (u n)) (hnorm n).le
    simpa only [div_self (hnorm n).ne',mul_div_assoc] using h
  have hlimit : Tendsto (fun n => ‖R‖*(‖z • (u n:H)-A (u n)‖/‖(u n:H)‖)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hresidual
  obtain ⟨n,hn⟩ := (hlimit.eventually_lt_const (by norm_num : (0:ℝ)<1)).exists
  exact (not_lt_of_ge (hbound n)) hn

#print axioms resolvent_domain_norm_le
#print axioms mem_complexSpectrum_of_normalized_approximate_eigenvectors
#print axioms mem_complexSpectrum_of_relative_approximate_eigenvectors

end Cantor.ThinSpectrum
