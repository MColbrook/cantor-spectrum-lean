module

public import Cantor.InverseSpectral.DirectCauchy.FarCircleGeometry
public import Cantor.InverseSpectral.DirectCauchy.UpperCompactHarnack

/-! # A genuine uniform ratio on the far comparison circle

The source functions are actual bounded continuous nonnegative symmetric
Denjoy harmonic functions with zero carrier trace outside the inner real
interval. Near the real axis the genuine scaled boundary Harnack theorem
applies in disks disjoint from that interval. Ordinary Harnack controls
the remaining fixed upper compact set; reflection covers the lower half.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped ComplexConjugate BoundedContinuousFunction

structure IsDenjoyBoundaryTest (K : Set ℝ) (u : ℂ →ᵇ ℝ) : Prop where
  harmonic : HarmonicOnNhd u (realCarrier K)ᶜ
  nonnegative : ∀z, 0 ≤ u z
  symmetric : ∀z, u (conj z)=u z
  zero_away : ∀z ∈ realCarrier K, (1/2 : ℝ) ≤ |z.re| → u z=0

theorem exists_uniform_far_circle_ratio :
    ∃C : ℝ, 1 ≤ C ∧ ∀K : Set ℝ, IsClosed K → ∀g : ℂ → ℝ,
      Continuous g → HarmonicOnNhd g (realCarrier K)ᶜ →
      (∀z ∈ (realCarrier K)ᶜ, 0 < g z) → (∀z ∈ realCarrier K, g z=0) →
      ∀u v : ℂ →ᵇ ℝ, IsDenjoyBoundaryTest K u → IsDenjoyBoundaryTest K v →
        ∀z : ℂ, ‖z‖=2 → u z*v I ≤ C*u I*v z := by
  obtain ⟨A,hA,hscaled⟩ := exists_uniform_scaled_denjoy_boundary_harnack
  obtain ⟨H,hH,hcompact⟩ := exists_upper_compact_reference_comparison
    (by norm_num : (0 : ℝ) < 1/2048) (by norm_num : (1/2048 : ℝ) ≤ 1)
  have hA0 : 0 ≤ A := by linarith
  have hH0 : 0 ≤ H := by linarith
  let C : ℝ := (H*H)*A+1
  have hprod0 : 0 ≤ (H*H)*A := mul_nonneg (mul_nonneg hH0 hH0) hA0
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hHsq : H*H ≤ C := by
    have h := mul_le_mul_of_nonneg_left hA (mul_nonneg hH0 hH0)
    dsimp only [C]
    nlinarith
  have hnearC : H*A*H ≤ C := by
    have heq : H*A*H=(H*H)*A := by ring
    rw [heq]
    dsimp only [C]
    linarith
  refine ⟨C,hC,?_⟩
  intro K hK g hgc hgh hgp hgz u v hu hv
  have hcomp (f : ℂ →ᵇ ℝ) (hf : IsDenjoyBoundaryTest K f)
      (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 3) (hi : (1/2048 : ℝ) ≤ z.im) :
      f z ≤ H*f I ∧ f I ≤ H*f z := by
    apply hcompact f _ (fun z _ => hf.nonnegative z) z hz hi
    intro w hw
    exact hf.harmonic w (fun hc => hw.1.ne' hc.1)
  have hnear (c : ℝ) (hc : |c|=2) (z : ℂ) (hz : z ∈ closedBall (c : ℂ) (1/512)) :
      u z*v I ≤ C*u I*v z := by
    have hlocal (f : ℂ →ᵇ ℝ) (hf : IsDenjoyBoundaryTest K f) :
        IsLocalDenjoyFunction K c ((1/64 : ℝ)*32) f := by
      refine ⟨hf.harmonic.mono (fun _ hw => hw.2),f.continuous.continuousOn,
        fun w _ => hf.nonnegative w,?_,fun w _ => hf.symmetric w⟩
      intro w hw
      apply hf.zero_away w hw.2
      apply far_source_ball_avoids_inner_interval hc
      convert hw.1 using 1 <;> norm_num
    let q := denjoySimilarity c (1/64) (2*I)
    have hqn : ‖q‖ ≤ 2+1/32 := by
      calc
        _ ≤ ‖(c : ℂ)‖+‖(1/64 : ℝ) • ((2 : ℂ)*I)‖ := norm_add_le _ _
        _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs,hc,norm_smul]; norm_num [norm_mul]
    have hq : q ∈ closedBall (0 : ℂ) 3 := mem_closedBall_zero_iff.mpr (by linarith)
    have hqi : (1/2048 : ℝ) ≤ q.im := by norm_num [q,denjoySimilarity,smul_eq_mul]
    have hqu := (hcomp u hu q hq hqi).1
    have hqv := (hcomp v hv q hq hqi).2
    have hb : u z*v q ≤ A*u q*v z :=
      hscaled K hK g hgc hgh hgp hgz c (1/64) (by norm_num) u v
        (hlocal u hu) (hlocal v hv) z (by convert hz using 1 <;> norm_num)
    calc
      u z*v I ≤ u z*(H*v q) := mul_le_mul_of_nonneg_left hqv (hu.nonnegative z)
      _ = H*(u z*v q) := by ring
      _ ≤ H*(A*u q*v z) := mul_le_mul_of_nonneg_left hb hH0
      _ = (H*A)*u q*v z := by ring
      _ ≤ (H*A)*(H*u I)*v z := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hqu (mul_nonneg hH0 hA0)) (hv.nonnegative z)
      _ = (H*A*H)*u I*v z := by ring
      _ ≤ C*u I*v z := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnearC (hu.nonnegative I)) (hv.nonnegative z)
  have hup (z : ℂ) (hzn : ‖z‖=2) (hzi : 0 ≤ z.im) : u z*v I ≤ C*u I*v z := by
    by_cases hhigh : (1/2048 : ℝ) ≤ z.im
    · have hz3 : z ∈ closedBall (0 : ℂ) 3 := mem_closedBall_zero_iff.mpr (by rw [hzn]; norm_num)
      have huC := (hcomp u hu z hz3 hhigh).1
      have hvC := (hcomp v hv z hz3 hhigh).2
      have hm := mul_le_mul huC hvC (hv.nonnegative I) (mul_nonneg hH0 (hu.nonnegative I))
      calc
        u z*v I ≤ (H*u I)*(H*v z) := hm
        _ = (H*H)*u I*v z := by ring
        _ ≤ C*u I*v z := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hHsq (hu.nonnegative I)) (hv.nonnegative z)
    · have hsmall : z.im ≤ (1/2048 : ℝ) := (lt_of_not_ge hhigh).le
      rcases near_real_far_circle hzn hzi hsmall with hp | hm
      · exact hnear 2 (by norm_num) z hp
      · exact hnear (-2) (by norm_num) z (by convert hm using 1 <;> norm_num)
  intro z hzn
  by_cases hzi : 0 ≤ z.im
  · exact hup z hzn hzi
  · have hi : 0 ≤ (conj z).im := by rw [Complex.conj_im]; linarith [lt_of_not_ge hzi]
    have h := hup (conj z) (by simpa using hzn) hi
    simpa only [hu.symmetric z,hv.symmetric z] using h

#print axioms exists_uniform_far_circle_ratio

end Cantor.InverseSpectral.DirectCauchy
