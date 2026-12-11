module

public import Cantor.InverseSpectral.DirectCauchy.AllDomainCauchy
public import Cantor.InverseSpectral.DirectCauchy.HarmonicMajorantTransfer
public import Cantor.InverseSpectral.DirectCauchy.Smirnov.VerticalTrace

/-! # The whole-domain Cauchy formula from an actual symmetric majorant

The actual cone moment supplies both local radial integrals. Symmetry
of the same harmonic majorant controls the reflected differential as
well. Actual vertical restrictions of the given nontangential traces
then supply the complete Cauchy jump identity on the carrier complement.
The cone moment is an explicit supporting premise in this file.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal ComplexConjugate

theorem cauchy_of_symmetric_majorant_and_cone_moment
    {K : Set ℝ} (hK : IsCompact K) (hK01 : K⊆Icc (0:ℝ) 1) (h0 : 0∈K)
    {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀t∈K,∀r : ℝ,0<r → r≤1 →
      ENNReal.ofReal (kappa*r)≤volume (K∩Ioo (t-r) (t+r)))
    {F : ℂ→ℂ} (hhol : DifferentiableOn ℂ F (realCarrier K)ᶜ)
    (hzero : Tendsto (fun z : ℂ => z*F z) (cobounded ℂ) (𝓝 0))
    {H : ℂ→ℝ} (hH : HarmonicOnNhd H (realCarrier K)ᶜ)
    (hH0 : ∀p∈(realCarrier K)ᶜ,0≤H p) (hHs : ∀p,H (conj p)=H p)
    {beta : ℝ} (hb : 0<beta)
    (hmajorant : ∀p∈(realCarrier K)ᶜ,‖F p‖^beta≤H p)
    (hcone : (∫⁻t in K,(coneMaximal H t)^beta⁻¹)<∞)
    {plus minus : ℝ→ℂ} (hpi : IntegrableOn plus K) (hmi : IntegrableOn minus K)
    (hp : ∀ᵐ(t : ℝ) ∂volume.restrict K,HasUpperNontangentialTrace F t (plus t))
    (hm : ∀ᵐ(t : ℝ) ∂volume.restrict K,HasLowerNontangentialTrace F t (minus t)) :
    EqOn F (boundaryCauchyIntegral K plus minus) (realCarrier K)ᶜ := by
  have hpos : 0<beta⁻¹ := inv_pos.mpr hb
  have hupperMajorant : ∀z∈upperHalfPlaneSet,‖F z‖≤(H z)^beta⁻¹ := by
    intro z hz
    have hzΩ : z∈(realCarrier K)ᶜ := fun h => hz.ne' h.1
    exact (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (hH0 z hzΩ) hb).mpr (hmajorant z hzΩ)
  have hlowerMajorant : ∀z∈upperHalfPlaneSet,‖conjugateReflection F z‖≤(H z)^beta⁻¹ := by
    intro z hz
    have hzΩ : conj z∈(realCarrier K)ᶜ := by
      intro h
      have hzi : 0<z.im := hz
      have h0 := h.1
      simp only [conj_im,neg_eq_zero] at h0
      exact hzi.ne' h0
    have hbnd := (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (hH0 _ hzΩ) hb).mpr
      (hmajorant _ hzΩ)
    simpa only [conjugateReflection,norm_conj,hHs] using! hbnd
  have hupper := radial_norm_integral_lt_top_of_harmonic_majorant
    hK.isClosed hK01 h0 hk hden hH hH0 hpos hcone hupperMajorant
  have hlower := radial_norm_integral_lt_top_of_harmonic_majorant
    hK.isClosed hK01 h0 hk hden hH hH0 hpos hcone hlowerMajorant
  apply cauchy_off_carrier_of_two_sided_radial_and_vertical_traces
    hK hK01 hhol hzero hupper hlower hpi hmi
  · filter_upwards [hp] with t ht
    exact ht.tendsto_vertical
  · filter_upwards [hm] with t ht
    exact ht.tendsto_vertical

#print axioms cauchy_of_symmetric_majorant_and_cone_moment

end Cantor.InverseSpectral.DirectCauchy
