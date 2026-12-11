module

public import Cantor.InverseSpectral.DirectCauchy.SubharmonicUpperSlices
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Genuine reflection and the lower-half-plane Poisson estimate

Complex conjugation is the actual real-linear volume-preserving isometry.
It preserves the real carrier, transports the proved submean inequalities,
and changes upper vertical approaches into lower vertical approaches.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ComplexConjugate

theorem conj_mem_compl_realCarrier {K : Set ℝ} {z : ℂ} (hz : z∈(realCarrier K)ᶜ) :
    conj z∈(realCarrier K)ᶜ := by
  intro h
  apply hz
  exact ⟨by simpa only [Complex.conj_im,neg_eq_zero] using h.1,
    by simpa only [Complex.conj_re] using h.2⟩

theorem subharmonicOn_conjugate_realCarrier {K : Set ℝ} {u : ℂ→ℝ}
    (hu : SubharmonicOn u (realCarrier K)ᶜ) :
    SubharmonicOn (fun z => u (conj z)) (realCarrier K)ᶜ := by
  let e : ℂ ≃ᵐ ℂ := Complex.conjLIE.toMeasurableEquiv
  have he : Isometry e := Complex.conjLIE.isometry
  have hvol : MeasurePreserving e volume volume := Complex.conjLIE.measurePreserving
  exact (subharmonicOn_comp_measurable_isometry hu e he hvol).mono
    (fun z hz => conj_mem_compl_realCarrier hz)

theorem bounded_subharmonic_lower_poisson_of_vertical_zero {K : Set ℝ} (hK : IsClosed K)
    {u : ℂ→ℝ} {M : ℝ} (hu : SubharmonicOn u (realCarrier K)ᶜ)
    (hu0 : ∀z∈(realCarrier K)ᶜ,0≤u z) (hub : ∀z∈(realCarrier K)ᶜ,u z≤M)
    (htrace : ∀ᵐ(t : ℝ) ∂volume.restrict K,
      Tendsto (fun eta : ℝ => u ((t:ℂ)-(eta:ℂ)*I)) (𝓝[>] 0) (𝓝 0))
    {p : ℂ} (hp : p.im<0) :
    u p≤M*(∫t in Kᶜ,upperHalfPlanePoissonKernel (conj p) t) := by
  have htr : ∀ᵐ(t : ℝ) ∂volume.restrict K,
      Tendsto (fun eta : ℝ => u (conj ((t:ℂ)+(eta:ℂ)*I))) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [htrace] with t ht
    simpa only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,sub_eq_add_neg] using ht
  have h := bounded_subharmonic_upper_poisson_of_vertical_zero hK
    (subharmonicOn_conjugate_realCarrier hu)
    (fun z hz => hu0 _ (conj_mem_compl_realCarrier hz))
    (fun z hz => hub _ (conj_mem_compl_realCarrier hz)) htr
    (p:=conj p) (by change 0<(conj p).im;simpa only [Complex.conj_im] using neg_pos.mpr hp)
  simpa only [Complex.conj_conj] using h

#print axioms conj_mem_compl_realCarrier
#print axioms subharmonicOn_conjugate_realCarrier
#print axioms bounded_subharmonic_lower_poisson_of_vertical_zero

end Cantor.InverseSpectral.DirectCauchy
