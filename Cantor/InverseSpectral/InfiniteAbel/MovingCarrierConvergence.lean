module

public import Cantor.InverseSpectral.InfiniteAbel.EventualBoundaryCompactness
public import Cantor.InverseSpectral.InfiniteAbel.CoordinateConvergence

/-! # Genuine harmonic stability for moving spectral carriers

Local eventual harmonicity and an actual eventual modulus at the original
carrier identify every subsequential harmonic limit by the proved bounded
Dirichlet uniqueness. Hence the whole family converges locally uniformly
on the entire plane and uniformly on every compact set. The statement
allows arbitrary finite carriers: no inclusion or uniform homogeneity of
the corrected finite spectra is assumed or inferred here. An application
must prove the explicit local harmonicity and boundary-modulus premises.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem tendstoLocallyUniformly_of_harmonic_exhaustion_and_eventual_trace
    {E : Set ℝ} (hE : IsClosed E) (h0 : (0 : ℝ) ∈ E) {kappa : ℝ} (hk : 0 < kappa)
    (hden : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1))
    {F : ℕ → ℂ → ℝ} {omega b : ℂ → ℝ}
    (hc : ∀ n, Continuous (F n)) (hbound : ∀ n z, F n z ∈ Icc (0 : ℝ) 1)
    (hlocal : ∀ x ∈ (realCarrier E)ᶜ, ∃ r > 0, ball x (2*r) ⊆ (realCarrier E)ᶜ ∧
      ∃ n0 : ℕ, ∀ n, HarmonicOnNhd (F (n+n0)) (ball x (2*r)))
    (hmod : ∀ x ∈ realCarrier E, ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
      ∀ᶠ n in atTop, ∀ z : ℂ, dist z x ≤ delta → |F n z-b x| < epsilon)
    (hoc : Continuous omega) (hoh : HarmonicOnNhd omega (realCarrier E)ᶜ)
    (hob : ∀ z, omega z ∈ Icc (0 : ℝ) 1) (hot : ∀ z ∈ realCarrier E, omega z = b z) :
    TendstoLocallyUniformly F omega atTop := by
  have hΩ : IsOpen (realCarrier E)ᶜ := (isClosed_realCarrier hE).isOpen_compl
  have hmod' : ∀ x ∉ (realCarrier E)ᶜ, ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
      ∀ᶠ n in atTop, ∀ z : ℂ, dist z x ≤ delta → |F n z-b x| < epsilon := by
    intro x hx
    exact hmod x (by simpa only [mem_compl_iff, not_not] using hx)
  have hconv : TendstoLocallyUniformlyOn F omega atTop (realCarrier E)ᶜ := by
    apply TauCeti.tendstoLocallyUniformlyOn_of_forall_exists_subseq hΩ
    intro psi hpsi
    have hlocal' := locally_eventually_harmonic_comp_strictMono hlocal psi hpsi
    have hmod'' := eventual_boundary_modulus_comp_strictMono hmod' psi hpsi
    obtain ⟨phi, hphi, v, hvc, hvh, hvb, hvt, hvconv⟩ :=
      exists_subseq_harmonic_eventual_boundary_limit hΩ (fun n => hc (psi n))
        (fun n z => hbound (psi n) z) hlocal' b hmod''
    have hvo : v = omega := bounded_harmonic_eq_of_same_homogeneous_trace hE h0 hk hden
      hvc hoc hvh hoh hvb hob (fun z hz => (hvt z (by simpa only [mem_compl_iff, not_not] using hz)).trans
        (hot z hz).symm)
    refine ⟨phi, hphi, ?_⟩
    have hsub := (tendstoLocallyUniformlyOn_univ.mpr hvconv).mono (subset_univ (realCarrier E)ᶜ)
    rwa [hvo] at hsub
  exact tendstoLocallyUniformly_of_interior_and_eventual_boundary_modulus hΩ hoc hconv
    (fun z hz => hot z (by simpa only [mem_compl_iff, not_not] using hz)) hmod'

theorem tendstoUniformlyOn_of_harmonic_exhaustion_and_eventual_trace
    {E : Set ℝ} (hE : IsClosed E) (h0 : (0 : ℝ) ∈ E) {kappa : ℝ} (hk : 0 < kappa)
    (hden : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1))
    {F : ℕ → ℂ → ℝ} {omega b : ℂ → ℝ}
    (hc : ∀ n, Continuous (F n)) (hbound : ∀ n z, F n z ∈ Icc (0 : ℝ) 1)
    (hlocal : ∀ x ∈ (realCarrier E)ᶜ, ∃ r > 0, ball x (2*r) ⊆ (realCarrier E)ᶜ ∧
      ∃ n0 : ℕ, ∀ n, HarmonicOnNhd (F (n+n0)) (ball x (2*r)))
    (hmod : ∀ x ∈ realCarrier E, ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
      ∀ᶠ n in atTop, ∀ z : ℂ, dist z x ≤ delta → |F n z-b x| < epsilon)
    (hoc : Continuous omega) (hoh : HarmonicOnNhd omega (realCarrier E)ᶜ)
    (hob : ∀ z, omega z ∈ Icc (0 : ℝ) 1) (hot : ∀ z ∈ realCarrier E, omega z = b z)
    {K : Set ℂ} (hK : IsCompact K) : TendstoUniformlyOn F omega atTop K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    ((tendstoLocallyUniformlyOn_univ.mpr
      (tendstoLocallyUniformly_of_harmonic_exhaustion_and_eventual_trace hE h0 hk hden hc hbound
        hlocal hmod hoc hoh hob hot)).mono (subset_univ K))

#print axioms tendstoLocallyUniformly_of_harmonic_exhaustion_and_eventual_trace
#print axioms tendstoUniformlyOn_of_harmonic_exhaustion_and_eventual_trace

end Cantor.InverseSpectral.InfiniteAbel
