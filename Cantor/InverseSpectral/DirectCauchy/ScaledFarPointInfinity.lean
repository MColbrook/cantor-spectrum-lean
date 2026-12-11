module

public import Cantor.InverseSpectral.DirectCauchy.ScaledFarInfinity
public import Cantor.InverseSpectral.DirectCauchy.PointInfinityHarnack

/-! # A universal supported-test ratio between far points and infinity

One exterior comparison supplies the same constant in both directions.
The point-to-infinity Harnack theorem is used only to handle a vanishing
reference denominator; its point-dependent constant disappears from
the conclusion. Thus the final constant is uniform in centre, scale,
far point and actual nonnegative supported boundary datum.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Metric Set Filter TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ComplexConjugate BoundedContinuousFunction

theorem exists_uniform_scaled_far_point_infinity_ratio_on_unit_carrier :
    ∃A : ℝ, 1 ≤ A ∧ ∀K : Set ℝ, IsClosed K → K ⊆ Icc 0 1 → ∀g : ℂ → ℝ,
      Continuous g → HarmonicOnNhd g (realCarrier K)ᶜ →
      (∀z ∈ (realCarrier K)ᶜ, 0 < g z) → (∀z ∈ realCarrier K, g z=0) →
      ∀c R : ℝ, 0 < R → ∀u v : ℂ →ᵇ ℝ,
        IsScaledDenjoyBoundaryTest K c R u → IsScaledDenjoyBoundaryTest K c R v →
        ∀a b : ℝ, Tendsto u (cobounded ℂ) (𝓝 a) → Tendsto v (cobounded ℂ) (𝓝 b) →
          ∀z : ℂ, 2 ≤ ‖z‖ →
            u (denjoySimilarity c R z)*b ≤ A*a*v (denjoySimilarity c R z) := by
  obtain ⟨C,hC,hfar⟩ := exists_uniform_far_exterior_ratio
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C*C,by nlinarith,?_⟩
  intro K hK hK01 g hgc hgh hgp hgz c R hR u v hu hv a b ha hb z hz
  let T : ℂ → ℂ := denjoySimilarity c R
  have hg := denjoySimilarity_positive_potential hgc hgh hgp hgz c hR
  have hpoint := hfar (denjoyScaledCarrier K c R) (isClosed_denjoyScaledCarrier hK c R)
    (g ∘ T) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
  have hUV := hpoint (denjoyTestPullback c R u) (denjoyTestPullback c R v)
    (hu.pullback hR) (hv.pullback hR) z hz
  change u (T z)*v (T I) ≤ C*u (T I)*v (T z) at hUV
  have hproper := tendsto_denjoySimilarity_cobounded c hR
  have hVU : b*u (T I) ≤ C*v (T I)*a := by
    apply le_of_tendsto_of_tendsto
      ((hb.comp hproper).mul_const (u (T I))) ((ha.comp hproper).const_mul (C*v (T I)))
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (2:ℝ)] with w hw
    exact hpoint (denjoyTestPullback c R v) (denjoyTestPullback c R u)
      (hv.pullback hR) (hu.pullback hR) w hw
  have ha0 : 0 ≤ a := ge_of_tendsto ha (Eventually.of_forall hu.nonnegative)
  have hb0 : 0 ≤ b := ge_of_tendsto hb (Eventually.of_forall hv.nonnegative)
  by_cases hbzero : b=0
  · rw [hbzero,mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC0 hC0) ha0) (hv.nonnegative _)
  have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbzero)
  have href : T I ∈ (realCarrier K)ᶜ := by
    intro h
    have him : (T I).im=R := by simp [T,denjoySimilarity]
    have hzero : (T I).im=0 := h.1
    linarith
  obtain ⟨D,hD,hbound⟩ := exists_point_infinity_harnack_on_unit_carrier hK hK01 href
  have hvb := (hbound v b hv.harmonic hv.nonnegative hb).2
  have hvpos : 0 < v (T I) := by
    by_contra hn
    have hnonpos : v (T I) ≤ 0 := le_of_not_gt hn
    have h := mul_le_mul_of_nonneg_left hnonpos (zero_le_one.trans hD)
    linarith
  apply (mul_le_mul_iff_right₀ hvpos).mp
  calc
    v (T I)*(u (T z)*b) = (u (T z)*v (T I))*b := by ring
    _ ≤ (C*u (T I)*v (T z))*b := mul_le_mul_of_nonneg_right hUV hb0
    _ = (C*v (T z))*(b*u (T I)) := by ring
    _ ≤ (C*v (T z))*(C*v (T I)*a) :=
      mul_le_mul_of_nonneg_left hVU (mul_nonneg hC0 (hv.nonnegative _))
    _ = v (T I)*(C*C*a*v (T z)) := by ring

#print axioms exists_uniform_scaled_far_point_infinity_ratio_on_unit_carrier

end Cantor.InverseSpectral.DirectCauchy
