module

public import Cantor.InverseSpectral.InfiniteAbel.EventualBoundaryExtension
public import Cantor.InverseSpectral.InfiniteAbel.HarmonicBoundaryCompactness

/-! # Actual harmonic compactness with eventual limiting-boundary estimates

The finite functions may live on different carriers and have different
values at the original carrier points. Genuine local eventual harmonicity,
boundedness and an eventual boundary modulus construct a continuous global
subsequential limit with the prescribed trace. No boundary equality for a
finite stage or subsequence/harmonic-limit oracle is assumed.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set TauCeti InnerProductSpace
open scoped Topology

theorem eventual_boundary_modulus_comp_strictMono {F : ℕ → ℂ → ℝ} {Ω : Set ℂ} {b : ℂ → ℝ}
    (hmod : ∀ x ∉ Ω, ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
      ∀ᶠ n in atTop, ∀ z : ℂ, dist z x ≤ delta → |F n z-b x| < epsilon)
    (phi : ℕ → ℕ) (hphi : StrictMono phi) :
    ∀ x ∉ Ω, ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
      ∀ᶠ n in atTop, ∀ z : ℂ, dist z x ≤ delta → |F (phi n) z-b x| < epsilon := by
  intro x hx epsilon hepsilon
  obtain ⟨delta, hdelta, hsmall⟩ := hmod x hx epsilon hepsilon
  exact ⟨delta, hdelta, hphi.tendsto_atTop.eventually hsmall⟩

theorem exists_subseq_harmonic_eventual_boundary_limit {F : ℕ → ℂ → ℝ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hc : ∀ n, Continuous (F n)) (hbound : ∀ n z, F n z ∈ Icc (0 : ℝ) 1)
    (hlocal : ∀ x ∈ Ω, ∃ r > 0, ball x (2*r) ⊆ Ω ∧
      ∃ n0 : ℕ, ∀ n, HarmonicOnNhd (F (n+n0)) (ball x (2*r))) (b : ℂ → ℝ)
    (hmod : ∀ x ∉ Ω, ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
      ∀ᶠ n in atTop, ∀ z : ℂ, dist z x ≤ delta → |F n z-b x| < epsilon) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧ ∃ omega : ℂ → ℝ,
      Continuous omega ∧ HarmonicOnNhd omega Ω ∧ (∀ z, omega z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∉ Ω, omega z = b z) ∧
      TendstoLocallyUniformly (fun n => F (phi n)) omega atTop := by
  classical
  obtain ⟨phi, hphi, v, hv, hharm, hconv⟩ := exists_subseq_harmonic_of_locally_eventually_harmonic
    hΩ (fun n => (hc n).continuousOn) (M := 1) (fun n z _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbound n z).1]
      exact (hbound n z).2) hlocal
  have hmod' := eventual_boundary_modulus_comp_strictMono hmod phi hphi
  let omega := boundaryLimitExtension Ω b v
  have hpoint : ∀ z, Tendsto (fun n => F (phi n) z) atTop (𝓝 (omega z)) :=
    tendsto_boundaryLimitExtension_of_eventual_modulus hconv hmod'
  have hoc : Continuous omega := continuous_boundaryLimitExtension_of_eventual_modulus hΩ hv hconv hmod'
  have htrace : ∀ z ∉ Ω, omega z = b z := fun z hz => boundaryLimitExtension_eq_boundary hz
  have hconv' : TendstoLocallyUniformlyOn (fun n => F (phi n)) omega atTop Ω := by
    apply hconv.congr_right
    intro z hz
    simp only [omega, boundaryLimitExtension, ite_eq_left hz]
  refine ⟨phi, hphi, omega, hoc, harmonicOnNhd_boundaryLimitExtension hΩ hharm, ?_, htrace, ?_⟩
  · intro z
    exact isClosed_Icc.mem_of_tendsto (hpoint z) (Eventually.of_forall (fun n => hbound (phi n) z))
  · exact tendstoLocallyUniformly_of_interior_and_eventual_boundary_modulus hΩ hoc hconv' htrace hmod'

#print axioms eventual_boundary_modulus_comp_strictMono
#print axioms exists_subseq_harmonic_eventual_boundary_limit

end Cantor.InverseSpectral.InfiniteAbel
