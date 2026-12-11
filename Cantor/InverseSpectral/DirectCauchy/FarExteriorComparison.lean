module

public import Cantor.InverseSpectral.DirectCauchy.FarCircleComparison
public import Cantor.InverseSpectral.DirectCauchy.ExteriorDiskComparison

/-! # Genuine exterior and infinity ratios for supported Denjoy boundary tests

The actual far-circle ratio is the inner boundary condition for the
proved bounded exterior maximum principle. Its logarithmic barrier
eliminates any infinity boundary premise. Actual planar limits of the
source functions then give the corresponding ratio at infinity.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Metric Set Filter TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ComplexConjugate BoundedContinuousFunction

theorem exists_uniform_far_exterior_ratio :
    ∃C : ℝ, 1 ≤ C ∧ ∀K : Set ℝ, IsClosed K → ∀g : ℂ → ℝ,
      Continuous g → HarmonicOnNhd g (realCarrier K)ᶜ →
      (∀z ∈ (realCarrier K)ᶜ, 0 < g z) → (∀z ∈ realCarrier K, g z=0) →
      ∀u v : ℂ →ᵇ ℝ, IsDenjoyBoundaryTest K u → IsDenjoyBoundaryTest K v →
        ∀z : ℂ, 2 ≤ ‖z‖ → u z*v I ≤ C*u I*v z := by
  obtain ⟨C,hC,hcircle⟩ := exists_uniform_far_circle_ratio
  refine ⟨C,hC,?_⟩
  intro K hK g hgc hgh hgp hgz u v hu hv
  let F : ℂ →ᵇ ℝ := (v I) • u-(C*u I) • v
  have hF (z : ℂ) : F z=v I*u z-(C*u I)*v z := rfl
  have hFH : HarmonicOnNhd (F : ℂ → ℝ) (realCarrier K)ᶜ := by
    have heq : (F : ℂ → ℝ)=(v I) • (u : ℂ → ℝ)-(C*u I) • (v : ℂ → ℝ) := rfl
    rw [heq]
    exact hu.harmonic.const_smul.sub hv.harmonic.const_smul
  have hbound (z : ℂ) (_ : (2 : ℝ) ≤ ‖z‖) : F z ≤ ‖F‖ :=
    (le_abs_self (F z)).trans (by simpa only [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm F z)
  have hinner (z : ℂ) (hz : ‖z‖=2) : F z ≤ 0 := by
    have h := hcircle K hK g hgc hgh hgp hgz u v hu hv z hz
    rw [hF]
    nlinarith
  have hcarrier (z : ℂ) (hzK : z ∈ realCarrier K) (hzn : (2 : ℝ) ≤ ‖z‖) : F z ≤ 0 := by
    have heq : z=(z.re : ℂ) := by apply Complex.ext <;> simp [hzK.1]
    conv at hzn => rw [heq]
    simp only [Complex.norm_real,Real.norm_eq_abs] at hzn
    rw [hF,hu.zero_away z hzK (by linarith),hv.zero_away z hzK (by linarith)]
    norm_num
  have hext := bounded_harmonic_nonpos_on_exterior_disk (isClosed_realCarrier hK) (by norm_num : (0 : ℝ) < 2)
    (hFH.mono (fun _ hz => hz.2)) F.continuous.continuousOn hbound hinner hcarrier
  intro z hz
  have h := hext z hz
  rw [hF] at h
  nlinarith

theorem exists_uniform_far_infinity_ratio :
    ∃C : ℝ, 1 ≤ C ∧ ∀K : Set ℝ, IsClosed K → ∀g : ℂ → ℝ,
      Continuous g → HarmonicOnNhd g (realCarrier K)ᶜ →
      (∀z ∈ (realCarrier K)ᶜ, 0 < g z) → (∀z ∈ realCarrier K, g z=0) →
      ∀u v : ℂ →ᵇ ℝ, IsDenjoyBoundaryTest K u → IsDenjoyBoundaryTest K v →
        ∀a b : ℝ, Tendsto u (cobounded ℂ) (𝓝 a) → Tendsto v (cobounded ℂ) (𝓝 b) →
          a*v I ≤ C*u I*b := by
  obtain ⟨C,hC,hexterior⟩ := exists_uniform_far_exterior_ratio
  refine ⟨C,hC,?_⟩
  intro K hK g hgc hgh hgp hgz u v hu hv a b ha hb
  have hleft := ha.mul_const (v I)
  have hright := hb.const_mul (C*u I)
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (2 : ℝ)] with z hz
  exact hexterior K hK g hgc hgh hgp hgz u v hu hv z hz

#print axioms exists_uniform_far_exterior_ratio
#print axioms exists_uniform_far_infinity_ratio

end Cantor.InverseSpectral.DirectCauchy
