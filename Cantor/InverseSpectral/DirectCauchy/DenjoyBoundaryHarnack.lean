module

public import Cantor.InverseSpectral.DirectCauchy.DenjoyGreenUpper
public import Cantor.InverseSpectral.DirectCauchy.DenjoyGreenLower

/-! # A genuine local symmetric Denjoy boundary Harnack ratio

The proved actual upper and lower paired Green comparisons combine to
give a ratio inequality. The hypotheses contain only actual harmonicity,
continuity, signs, zero carrier values, reflection symmetry and genuine
Perron barriers. No harmonic comparison or direct Cauchy premise is used.
The radii are explicitly 32, 8 and 1/8; no sharper window is asserted.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set TauCeti InnerProductSpace
open Cantor.Operators Cantor.InverseSpectral.Realization.Boundary
open scoped ComplexConjugate

theorem exists_uniform_denjoy_boundary_harnack :
    ∃C : ℝ, 1 ≤ C ∧ ∀K : Set ℝ, ∀hK : IsClosed K,
      (∀ξ ∈ frontier (denjoyBallDomain K hK 8 : Set ℂ), ∃w : ℂ → ℝ,
        IsBarrier (denjoyBallDomain K hK 8 : Set ℂ) ξ w) →
      ∀u v : ℂ → ℝ,
        HarmonicOnNhd u (ball 0 32 \ realCarrier K) →
        ContinuousOn u (closedBall 0 32) →
        (∀z ∈ closedBall (0 : ℂ) 32, 0 ≤ u z) →
        (∀z ∈ ball (0 : ℂ) 32 ∩ realCarrier K, u z=0) →
        (∀z ∈ closedBall (0 : ℂ) 32, u (conj z)=u z) →
        HarmonicOnNhd v (ball 0 32 \ realCarrier K) →
        ContinuousOn v (closedBall 0 32) →
        (∀z ∈ closedBall (0 : ℂ) 32, 0 ≤ v z) →
        (∀z ∈ ball (0 : ℂ) 32 ∩ realCarrier K, v z=0) →
        (∀z ∈ closedBall (0 : ℂ) 32, v (conj z)=v z) →
        ∀p ∈ closedBall (0 : ℂ) (1/8), u p*v (2*I) ≤ C*u (2*I)*v p := by
  obtain ⟨A,hA,hupper⟩ := exists_uniform_denjoy_green_upper_comparison
  obtain ⟨B,hB,hlower⟩ := exists_uniform_denjoy_green_lower_comparison
  let C : ℝ := A*B
  have hC : 1 ≤ C := by
    simpa only [C,one_mul] using mul_le_mul hA hB (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ A)
  refine ⟨C,hC,?_⟩
  intro K hK hreg u v hu huc hun huz hus hv hvc hvn hvz hvs p hp
  have hpn : ‖p‖ ≤ (1/8 : ℝ) := mem_closedBall_zero_iff.mp hp
  have hp32 : p ∈ closedBall (0 : ℂ) 32 :=
    closedBall_subset_closedBall (by norm_num : (1/8 : ℝ) ≤ 32) hp
  have hnur : 0 ≤ u (2*I) := hun _ (by norm_num [norm_mul])
  have hnvr : 0 ≤ v (2*I) := hvn _ (by norm_num [norm_mul])
  by_cases hpK : p ∈ realCarrier K
  · have hpball : p ∈ ball (0 : ℂ) 32 := mem_ball_zero_iff.mpr (by linarith)
    rw [huz p ⟨hpball,hpK⟩,zero_mul]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans hC) hnur) (hvn p hp32)
  · have hpΩ : p ∈ denjoyBallDomain K hK 8 :=
      ⟨mem_ball_zero_iff.mpr (by linarith),hpK⟩
    let P : ℝ := perronGreen (denjoyBallDomain K hK 8) (2*I) p+
      perronGreen (denjoyBallDomain K hK 8) (-2*I) p
    have hU : u p ≤ A*u (2*I)*P := hupper K hK hreg u hu huc hun huz hus p hpΩ hpn
    have hL : v (2*I)*P ≤ B*v p := hlower K hK hreg v hv hvc hvn hvs p hpΩ hpn
    calc
      u p*v (2*I) ≤ (A*u (2*I)*P)*v (2*I) := mul_le_mul_of_nonneg_right hU hnvr
      _ = (A*u (2*I))*(v (2*I)*P) := by ring
      _ ≤ (A*u (2*I))*(B*v p) := mul_le_mul_of_nonneg_left hL (mul_nonneg (by linarith) hnur)
      _ = C*u (2*I)*v p := by dsimp only [C]; ring

#print axioms exists_uniform_denjoy_boundary_harnack

end Cantor.InverseSpectral.DirectCauchy
