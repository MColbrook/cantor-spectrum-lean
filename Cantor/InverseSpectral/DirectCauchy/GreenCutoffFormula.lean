module

public import Cantor.InverseSpectral.DirectCauchy.GreenSourceEvaluation
public import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! # Genuine Green representation of smooth boundary cutoffs

The actual harmonic extension minus its smooth boundary datum has zero
boundary values and actual L² forcing. The proved source identity yields
the cutoff formula. The boundary datum may be nonzero on the real carrier;
its support is not assumed to be compactly contained in the domain.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Topology ContDiff Gradient Laplacian Distributions

theorem harmonic_extension_green_cutoff_formula {Ω : Opens ℂ}
    (hb : IsBounded (Ω : Set ℂ))
    (hreg : ∀ξ ∈ frontier (Ω : Set ℂ), ∃w : ℂ → ℝ, IsBarrier (Ω : Set ℂ) ξ w)
    {χ H : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hH : HarmonicOnNhd H Ω) (hHc : ContinuousOn H (closure (Ω : Set ℂ)))
    (hHb : EqOn H χ (frontier (Ω : Set ℂ)))
    {p : ℂ} (hp : p ∈ Ω) (hnearp : ∀ᶠz in 𝓝 p, Δ χ z = 0) :
    H p = χ p + (1/(2*Real.pi)) * ∫z in Ω, perronGreen Ω p z * Δ χ z := by
  let v : ℂ → ℝ := H-χ
  have hHd : ContDiffOn ℝ ∞ H Ω := fun z hz => (hH z hz).analyticAt.contDiffAt.contDiffWithinAt
  have hv : ContDiffOn ℝ ∞ v Ω := hHd.sub hχ.contDiffOn
  have hvc : ContinuousOn v (closure (Ω : Set ℂ)) := hHc.sub hχ.continuous.continuousOn
  have hv0 : ∀ξ ∈ frontier (Ω : Set ℂ), v ξ = 0 := by
    intro ξ hξ
    change H ξ-χ ξ=0
    exact sub_eq_zero.mpr (hHb hξ)
  have hΔv (z : ℂ) (hz : z ∈ Ω) : Δ v z = -Δ χ z := by
    change Δ (H-χ) z = _
    rw [((hH z hz).1).laplacian_sub
      (hχ.contDiffAt.of_le (by simp)),(hH z hz).2.self_of_nhds]
    simp only [Pi.zero_apply,zero_sub]
  have hχLp : MemLp (Δ χ) 2 (volume.restrict (Ω : Set ℂ)) :=
    (hχ.of_le (by simp)).continuous_laplacian.continuousOn.memLp_restrict_of_subset_isCompact
      hb.isCompact_closure Ω.isOpen.measurableSet subset_closure 2
  have hforce : MemLp (Δ v) 2 (volume.restrict (Ω : Set ℂ)) := by
    have heq : Δ v =ᵐ[volume.restrict (Ω : Set ℂ)] -Δ χ := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
      exact hΔv z hz
    exact (memLp_congr_ae heq).mpr hχLp.neg
  have hnearv : ∀ᶠz in 𝓝 p, Δ v z = 0 := by
    filter_upwards [Ω.isOpen.mem_nhds hp,hnearp] with z hz hχz
    rw [hΔv z hz,hχz,neg_zero]
  have hs := classical_zero_boundary_green_source hb hreg hp hv hvc hv0 hforce hnearv
  have hi : (∫z in Ω, perronGreen Ω p z * Δ v z) =
      -(∫z in Ω, perronGreen Ω p z * Δ χ z) := by
    calc
      _ = ∫z in Ω, -(perronGreen Ω p z * Δ χ z) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
        rw [hΔv z hz,mul_neg]
      _ = _ := integral_neg _
  rw [hi] at hs
  change -(∫z in Ω, perronGreen Ω p z * Δ χ z) = -(2*Real.pi)*(H p-χ p) at hs
  have hπ : 2*Real.pi ≠ 0 := ne_of_gt (by positivity)
  field_simp
  nlinarith

theorem exists_harmonic_extension_green_cutoff_formula {Ω : Opens ℂ}
    (hb : IsBounded (Ω : Set ℂ))
    (hreg : ∀ξ ∈ frontier (Ω : Set ℂ), ∃w : ℂ → ℝ, IsBarrier (Ω : Set ℂ) ξ w)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ∃H : ℂ → ℝ, HarmonicOnNhd H Ω ∧ ContinuousOn H (closure (Ω : Set ℂ)) ∧
      EqOn H χ (frontier (Ω : Set ℂ)) ∧
      ∀p ∈ Ω, (∀ᶠz in 𝓝 p, Δ χ z = 0) →
        H p = χ p + (1/(2*Real.pi)) * ∫z in Ω, perronGreen Ω p z * Δ χ z := by
  obtain ⟨H,hH,hHc,hHb⟩ := exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier
    Ω.isOpen hb hreg hχ.continuous.continuousOn
  exact ⟨H,hH,hHc,hHb,fun p hp hnear =>
    harmonic_extension_green_cutoff_formula hb hreg hχ hH hHc hHb hp hnear⟩

#print axioms harmonic_extension_green_cutoff_formula
#print axioms exists_harmonic_extension_green_cutoff_formula

end Cantor.Operators
