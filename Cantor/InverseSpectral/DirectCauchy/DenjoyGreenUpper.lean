module

public import Cantor.InverseSpectral.DirectCauchy.CutoffDomination

/-! # A genuine universal upper comparison with paired local Green functions

The proved Carleson upper estimate controls the outer circle. A fixed
ordinary Harnack comparison uses the common reference at 2i. Actual
cutoff domination and the constructed cutoff Green bound finish the
comparison. No boundary Harnack ratio or comparison conclusion is supplied.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Metric Set TauCeti InnerProductSpace
open Cantor.Operators Cantor.InverseSpectral.Realization.Boundary
open scoped ComplexConjugate

theorem exists_uniform_denjoy_green_upper_comparison :
    ∃C : ℝ, 1 ≤ C ∧ ∀K : Set ℝ, ∀hK : IsClosed K,
      (∀ξ ∈ frontier (denjoyBallDomain K hK 8 : Set ℂ), ∃w : ℂ → ℝ,
        IsBarrier (denjoyBallDomain K hK 8 : Set ℂ) ξ w) →
      ∀u : ℂ → ℝ,
        HarmonicOnNhd u (ball 0 32 \ realCarrier K) →
        ContinuousOn u (closedBall 0 32) →
        (∀z ∈ closedBall (0 : ℂ) 32, 0 ≤ u z) →
        (∀z ∈ ball (0 : ℂ) 32 ∩ realCarrier K, u z=0) →
        (∀z ∈ closedBall (0 : ℂ) 32, u (conj z)=u z) →
        ∀p ∈ denjoyBallDomain K hK 8, ‖p‖ ≤ (1/8 : ℝ) →
          u p ≤ C*u (2*I)*(perronGreen (denjoyBallDomain K hK 8) (2*I) p +
            perronGreen (denjoyBallDomain K hK 8) (-2*I) p) := by
  obtain ⟨C0,hC0,hlocal⟩ := exists_uniform_scaled_denjoy_carleson_bound
  obtain ⟨CH,hCH,hupper⟩ := exists_uniform_outer_reference_comparison
  obtain ⟨CG,hCG,hpotential⟩ := exists_uniform_cutoff_potential_green_bound
  let C : ℝ := (C0*CH)*CG
  have hC0CH : 1 ≤ C0*CH := by
    simpa only [one_mul] using mul_le_mul hC0 hCH (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ C0)
  have hC : 1 ≤ C := by
    simpa only [C,one_mul] using mul_le_mul hC0CH hCG (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith : 0 ≤ C0*CH)
  have hC00 : 0 ≤ C0 := by linarith
  have hCH0 : 0 ≤ CH := by linarith
  refine ⟨C,hC,?_⟩
  intro K hK hreg u hu huc hn hz hsym
  have huH : HarmonicOnNhd u (UpperHalfPlane.upperHalfPlaneSet ∩ ball 0 32) := by
    intro z h
    exact hu z ⟨h.2,fun hc => h.1.ne' hc.1⟩
  have hnH (z : ℂ) (h : z ∈ UpperHalfPlane.upperHalfPlaneSet ∩ ball (0 : ℂ) 32) : 0 ≤ u z :=
    hn z (ball_subset_closedBall h.2)
  have hnref : 0 ≤ u (2*I) := hn _ (by norm_num [norm_mul])
  have href : u (16*I) ≤ CH*u (2*I) :=
    (hupper u huH hnH (16*I) (by norm_num [norm_mul]) (by norm_num)).1
  have hradius : (2 : ℝ)*16=32 := by norm_num
  have hhalf : (16 : ℝ)/2=8 := by norm_num
  have hloc : ∀z ∈ closedBall (0 : ℂ) 8, u z ≤ C0*u (16*I) := by
    intro z hz8
    have h := hlocal K hK 0 16 (by norm_num) u
      (by simpa only [Complex.ofReal_zero,hradius] using! hu)
      (by simpa only [Complex.ofReal_zero,hradius] using! huc)
      (by simpa only [Complex.ofReal_zero,hradius] using! hn)
      (by simpa only [Complex.ofReal_zero,hradius] using! hz)
      (by simpa only [Complex.ofReal_zero,hradius] using! hsym) z
      (by simpa only [Complex.ofReal_zero,hhalf] using! hz8)
    convert h using 1 <;> norm_num
  let M : ℝ := C0*CH*u (2*I)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hC00 hCH0) hnref
  have houter (z : ℂ) (hz8 : z ∈ closedBall (0 : ℂ) 8) : u z ≤ M := by
    have h := (hloc z hz8).trans (mul_le_mul_of_nonneg_left href hC00)
    simpa only [M,mul_assoc] using h
  obtain ⟨H,hH,hHc,hHb,hHbounds,hHgreen⟩ := hpotential K hK hreg
  have hz8 (z : ℂ) (h : z ∈ closedBall (0 : ℂ) 8 ∩ realCarrier K) : u z=0 := by
    have hn8 : ‖z‖ ≤ 8 := mem_closedBall_zero_iff.mp h.1
    exact hz z ⟨mem_ball_zero_iff.mpr (by linarith),h.2⟩
  have hdom := harmonic_le_mul_cutoff_extension hK hH hHc hHb (fun z hz => (hHbounds z hz).1)
    (hu.mono (fun z h => ⟨ball_subset_ball (by norm_num : (8 : ℝ) ≤ 32) h.1,h.2⟩))
    (huc.mono (closedBall_subset_closedBall (by norm_num : (8 : ℝ) ≤ 32)))
    hz8 hM houter
  intro p hp hpn
  calc
      u p ≤ M*H p := hdom p hp
      _ ≤ M*(CG*(perronGreen (denjoyBallDomain K hK 8) (2*I) p+
          perronGreen (denjoyBallDomain K hK 8) (-2*I) p)) :=
        mul_le_mul_of_nonneg_left (hHgreen p hp hpn) hM
      _ = C*u (2*I)*(perronGreen (denjoyBallDomain K hK 8) (2*I) p+
          perronGreen (denjoyBallDomain K hK 8) (-2*I) p) := by dsimp [M,C]; ring

#print axioms exists_uniform_denjoy_green_upper_comparison

end Cantor.InverseSpectral.DirectCauchy
