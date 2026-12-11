module

public import Cantor.InverseSpectral.DirectCauchy.SymmetricHeightMoment
public import Cantor.InverseSpectral.DirectCauchy.ZeroCarrierHalfMean

/-! # A genuine universal Carleson bound in a symmetric Denjoy disk

The actual zero-carrier small-power mean inequality and the proved
half-power area estimate give a uniform local upper bound. The carrier
is any closed real set, and no boundary Harnack ratio or comparison
conclusion is an input.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set MeasureTheory TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ComplexConjugate

theorem exists_uniform_denjoy_carleson_bound :
    ∃C : ℝ, 1 ≤ C ∧ ∀K : Set ℝ, IsClosed K → ∀u : ℂ → ℝ,
      HarmonicOnNhd u (ball 0 2 \ realCarrier K) →
      ContinuousOn u (closedBall 0 2) →
      (∀z ∈ closedBall (0 : ℂ) 2, 0 ≤ u z) →
      (∀z ∈ ball (0 : ℂ) 2 ∩ realCarrier K, u z = 0) →
      (∀z ∈ closedBall (0 : ℂ) 2, u (conj z) = u z) →
      ∀z ∈ closedBall (0 : ℂ) (1/2), u z ≤ C * u I := by
  obtain ⟨A, hA, hmoment⟩ := exists_uniform_symmetric_sqrt_moment_bound
  let C : ℝ := ((64 / Real.pi) * A)^2 + 1
  refine ⟨C, by dsimp [C]; nlinarith [sq_nonneg ((64 / Real.pi) * A)], ?_⟩
  intro K hK u hu huc hn hz hsym z hzc
  have hnormz : ‖z‖ ≤ 1/2 := mem_closedBall_zero_iff.mp hzc
  have hsmallClosed : closedBall z (1/2) ⊆ closedBall (0 : ℂ) 2 := by
    intro w hw
    have hdist : dist w z ≤ 1/2 := mem_closedBall.mp hw
    rw [mem_closedBall, dist_zero_right]
    have ht := dist_triangle w z (0 : ℂ)
    rw [dist_zero_right, dist_zero_right] at ht
    linarith
  have hsmallOpen : ball z (1/2) ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    have hdist : dist w z < 1/2 := mem_ball.mp hw
    rw [mem_ball, dist_zero_right]
    have ht := dist_triangle w z (0 : ℂ)
    rw [dist_zero_right, dist_zero_right] at ht
    linarith
  have hsmallTwo : ball z (1/2) ⊆ ball (0 : ℂ) 2 :=
    hsmallOpen.trans (ball_subset_ball (by norm_num))
  have hmean := sqrt_value_le_local_integral_of_zero_carrier (isClosed_realCarrier hK)
    (by norm_num : (0 : ℝ) < 1/2) (huc.mono hsmallClosed)
    (hu.mono (fun w hw => ⟨hsmallTwo hw.1, hw.2⟩))
    (fun w hw => hn w (hsmallClosed hw)) (fun w hw => hz w ⟨hsmallTwo hw.1, hw.2⟩)
  have hcoef : 16 / (Real.pi * (1/2 : ℝ)^2) = 64 / Real.pi := by ring
  rw [hcoef] at hmean
  have hi : IntegrableOn (fun w => Real.sqrt (u w)) (ball (0 : ℂ) 1) :=
    ((Real.continuous_sqrt.comp_continuousOn huc).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)))
  have hint : (∫w in ball z (1/2), Real.sqrt (u w)) ≤
      ∫w in ball (0 : ℂ) 1, Real.sqrt (u w) :=
    setIntegral_mono_set hi (ae_of_all _ (fun _ => Real.sqrt_nonneg _)) hsmallOpen.eventuallySubset
  have huH : HarmonicOnNhd u (UpperHalfPlane.upperHalfPlaneSet ∩ ball 0 2) := by
    apply hu.mono
    intro w hw
    refine ⟨hw.2, ?_⟩
    intro hcarrier
    exact hw.1.ne' hcarrier.1
  have hmomentU := hmoment u huH huc hn hsym
  have hsqrt : Real.sqrt (u z) ≤ ((64 / Real.pi) * A) * Real.sqrt (u I) := by
    calc
      _ ≤ (64 / Real.pi) * ∫w in ball (0 : ℂ) 1, Real.sqrt (u w) :=
        hmean.trans (mul_le_mul_of_nonneg_left hint (by positivity))
      _ ≤ (64 / Real.pi) * (A * Real.sqrt (u I)) :=
        mul_le_mul_of_nonneg_left hmomentU (by positivity)
      _ = _ := by ring
  have hnI : 0 ≤ u I := hn I (by norm_num)
  have hnz : 0 ≤ u z := hn z (closedBall_subset_closedBall (by norm_num : (1/2 : ℝ) ≤ 2) hzc)
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg (u z)) (by positivity :
    0 ≤ ((64 / Real.pi) * A) * Real.sqrt (u I))).2 hsqrt
  rw [Real.sq_sqrt hnz, mul_pow, Real.sq_sqrt hnI] at hsq
  dsimp only [C]
  nlinarith

#print axioms exists_uniform_denjoy_carleson_bound

end Cantor.InverseSpectral.DirectCauchy
