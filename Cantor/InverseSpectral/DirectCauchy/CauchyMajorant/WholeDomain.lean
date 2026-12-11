module

public import Cantor.InverseSpectral.DirectCauchy.CauchyMajorant.UpperPointBound
public import Cantor.InverseSpectral.DirectCauchy.DenjoyClass

/-! # A genuine whole-domain Cauchy power majorant

Reflection of the actual real measure handles the lower half-plane;
the actual support bound handles planar infinity. Thus a symmetric
nonnegative harmonic extension controlling the upper compact region
gives an actual power majorant on the entire carrier complement.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.InverseSpectral.Realization.Boundary
open scoped ComplexConjugate

theorem whole_domain_cauchy_power_majorant_of_upper_control {K : Set ℝ}
    (hK01 : K⊆Icc (0:ℝ) 1) (rho : Measure ℝ) [IsFiniteMeasure rho]
    (hrho : ∀ᵐt∂rho,t∈K) {beta : ℝ} (hbeta : 0<beta)
    {H : ℂ→ℝ} (hH : HarmonicOnNhd H (realCarrier K)ᶜ)
    (hH0 : ∀z∈(realCarrier K)ᶜ,0≤H z) (hsym : ∀z,H (conj z)=H z)
    {D : ℝ} (hD : 0<D)
    (hupper : ∀z∈(realCarrier K)ᶜ,0≤z.im → ‖z‖≤2 →
      ‖resolventTransform rho z‖^beta≤D*H z) :
    ∃V : ℂ→ℝ,HarmonicOnNhd V (realCarrier K)ᶜ ∧
      (∀z∈(realCarrier K)ᶜ,0≤V z) ∧
      ∀z∈(realCarrier K)ᶜ,‖resolventTransform rho z‖^beta≤V z := by
  let V : ℂ→ℝ := fun z => D*H z+(rho.real univ)^beta
  have hmass0 : 0≤(rho.real univ)^beta := Real.rpow_nonneg measureReal_nonneg _
  have hV : HarmonicOnNhd V (realCarrier K)ᶜ := by
    have ht := (hH.const_smul (c:=D)).add (harmonicOnNhd_const ((rho.real univ)^beta))
    simpa only [V,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using! ht
  refine ⟨V,hV,fun z hz => add_nonneg (mul_nonneg hD.le (hH0 z hz)) hmass0,?_⟩
  intro z hz
  by_cases hzn : ‖z‖≤2
  · have hlocal : ‖resolventTransform rho z‖^beta≤D*H z := by
      by_cases hzi : 0≤z.im
      · exact hupper z hz hzi hzn
      · have hcz : conj z∈(realCarrier K)ᶜ := by
          intro hc
          apply hz
          refine ⟨?_,?_⟩
          · simpa only [Complex.conj_im,neg_eq_zero] using hc.1
          · simpa only [Complex.conj_re] using hc.2
        have hci : 0≤(conj z).im := by
          simpa only [Complex.conj_im] using neg_nonneg.mpr (le_of_lt (lt_of_not_ge hzi))
        have ht := hupper (conj z) hcz hci (by simpa only [norm_conj] using hzn)
        simpa only [rho.resolventTransform_conj,norm_conj,hsym] using ht
    exact hlocal.trans (le_add_of_nonneg_right hmass0)
  · have hfar := norm_cauchy_transform_le_mass_far hK01 rho hrho (le_of_lt (lt_of_not_ge hzn))
    have ht := Real.rpow_le_rpow (norm_nonneg _) hfar hbeta.le
    exact ht.trans (le_add_of_nonneg_left (mul_nonneg hD.le (hH0 z hz)))

#print axioms whole_domain_cauchy_power_majorant_of_upper_control

end Cantor.InverseSpectral.DirectCauchy
