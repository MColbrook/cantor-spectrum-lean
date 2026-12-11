module

public import Cantor.InverseSpectral.DirectCauchy.DominatedBoundaryIntegral
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence

/-! # Actual harmonic extension of integrable carrier data

The function is the literal integral against the actual point harmonic
measures. Compact-uniform measure domination gives compact-uniform L1
error bounds. Actual continuous Dirichlet solutions therefore converge
locally uniformly to that integral, and the canonical harmonic limit
theorem proves harmonicity. Measurability of a chosen density kernel is
not postulated. This theorem concerns interior harmonic extension; it
does not yet assert boundary traces or a maximal-function estimate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

def boundaryHarmonicIntegral {K : Set ℝ} (mu : ℂ→Measure K) (g : K→ℝ) (p : ℂ) : ℝ :=
  ∫x,g x∂mu p

theorem integrable_boundary_datum_at_point {K : Set ℝ}
    {mu : ℂ→Measure K} {nu : Measure K}
    (hdom : ∀S : Set ℂ,IsCompact S → S⊆(realCarrier K)ᶜ →
      ∃C : ℝ,0≤C ∧ ∀p∈S,mu p≤ENNReal.ofReal C•nu)
    {g : K→ℝ} (hg : Integrable g nu) {p : ℂ} (hp : p∈(realCarrier K)ᶜ) :
    Integrable g (mu p) := by
  obtain ⟨C,hC,hbound⟩ := hdom {p} isCompact_singleton
    (by intro z hz;simpa only [mem_singleton_iff.mp hz] using! hp)
  exact hg.of_measure_le_smul ENNReal.ofReal_ne_top (hbound p (mem_singleton _))

theorem locally_uniform_boundary_integral {K : Set ℝ}
    {mu : ℂ→Measure K} {nu : Measure K}
    (hmu : ∀p,IsHarmonicMeasureAtPoint K p (mu p))
    (hdom : ∀S : Set ℂ,IsCompact S → S⊆(realCarrier K)ᶜ →
      ∃C : ℝ,0≤C ∧ ∀p∈S,mu p≤ENNReal.ofReal C•nu)
    (hK : IsClosed K) {g : K→ℝ} (hg : Integrable g nu)
    {f : ℕ→C(K,ℝ)} (hfi : ∀n,Integrable (f n) nu)
    (herror : Tendsto (fun n => ∫x,‖g x-f n x‖∂nu) atTop (𝓝 0))
    (W : ∀n,BoundedDirichletInfinityWitness K (f n)) :
    TendstoLocallyUniformlyOn (fun n => (W n).extension)
      (boundaryHarmonicIntegral mu g) atTop (realCarrier K)ᶜ := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact (isClosed_realCarrier hK).isOpen_compl).2
  intro S hSK hS
  obtain ⟨C,hC,hbound⟩ := hdom S hS hSK
  have hprod : Tendsto (fun n => C*(∫x,‖g x-f n x‖∂nu)) atTop (𝓝 0) := by
    simpa only [mul_zero] using! tendsto_const_nhds.mul herror
  apply Metric.tendstoUniformlyOn_iff.2
  intro epsilon hepsilon
  filter_upwards [(tendsto_order.mp hprod).2 epsilon hepsilon] with n hn p hp
  have hval : (W n).extension p=∫x,f n x∂mu p := ((hmu p).2.2 (f n) (W n)).symm
  rw [hval,Real.dist_eq]
  simpa only [boundaryHarmonicIntegral,abs_sub_comm] using!
    (integral_error_le_of_measure_le_smul hC (hbound p hp) hg (hfi n)).trans_lt hn

theorem harmonic_boundary_integral_of_actual_measures {K : Set ℝ} [CompactSpace K]
    {mu : ℂ→Measure K} {nu : Measure K} [nu.Regular]
    (hmu : ∀p,IsHarmonicMeasureAtPoint K p (mu p))
    (hdom : ∀S : Set ℂ,IsCompact S → S⊆(realCarrier K)ᶜ →
      ∃C : ℝ,0≤C ∧ ∀p∈S,mu p≤ENNReal.ofReal C•nu)
    (hK : IsClosed K)
    (hsolve : ∀f : C(K,ℝ),Nonempty (BoundedDirichletInfinityWitness K f))
    {g : K→ℝ} (hg : Integrable g nu) :
    HarmonicOnNhd (boundaryHarmonicIntegral mu g) (realCarrier K)ᶜ := by
  obtain ⟨f,hfi,herror⟩ := exists_continuous_L1_approximation hg
  let W : ∀n,BoundedDirichletInfinityWitness K (f n) := fun n => Classical.choice (hsolve (f n))
  exact harmonicOnNhd_of_tendstoLocallyUniformlyOn (isClosed_realCarrier hK).isOpen_compl
    (Eventually.of_forall (fun n => (W n).harmonic))
    (locally_uniform_boundary_integral hmu hdom hK hg hfi herror W)

theorem boundary_harmonic_integral_nonneg {K : Set ℝ}
    {mu : ℂ→Measure K} {nu : Measure K}
    (hdom : ∀S : Set ℂ,IsCompact S → S⊆(realCarrier K)ᶜ →
      ∃C : ℝ,0≤C ∧ ∀p∈S,mu p≤ENNReal.ofReal C•nu)
    {g : K→ℝ} (hg0 : ∀ᵐx∂nu,0≤g x) {p : ℂ} (hp : p∈(realCarrier K)ᶜ) :
    0≤boundaryHarmonicIntegral mu g p := by
  obtain ⟨C,hC,hbound⟩ := hdom {p} isCompact_singleton
    (by intro z hz;simpa only [mem_singleton_iff.mp hz] using! hp)
  exact integral_nonneg_of_ae
    ((Measure.absolutelyContinuous_of_le_smul (hbound p (mem_singleton _))).ae_le hg0)

#print axioms integrable_boundary_datum_at_point
#print axioms locally_uniform_boundary_integral
#print axioms harmonic_boundary_integral_of_actual_measures
#print axioms boundary_harmonic_integral_nonneg

end Cantor.InverseSpectral.DirectCauchy
