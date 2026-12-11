module

public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenReciprocity
public import TauCeti.Analysis.PDE.Harnack.Basic

/-! # A genuine common Martin majorant at the holomorphic factor's base point

A fixed ball containing -1 and i avoids the entire nonnegative real ray.
Canonical compact Harnack comparison on that actual ball, followed by
actual Green reciprocity and the proved fixed-pole Martin bound, gives
one constant for every real divisor pole in a positive spectral gap.
It is a constructed comparison constant, not an assumed Green estimate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem comparison_ball_real_negative {z : ℂ}
    (hz : z ∈ ball ((-1 : ℂ)+I) (5/4 : ℝ)) (him : z.im = 0) : z.re < 0 := by
  have hn : ‖z-((-1 : ℂ)+I)‖ < (5/4 : ℝ) := mem_ball_iff_norm.mp hz
  have hs : ‖z-((-1 : ℂ)+I)‖^2 = (z.re+1)^2+(z.im-1)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, add_re, neg_re, one_re, I_re, add_zero, sub_neg_eq_add,
      sub_im, add_im, neg_im, one_im, I_im, neg_zero, zero_add]
    ring
  by_contra hneg
  have hre : 0 ≤ z.re := le_of_not_gt hneg
  rw [him] at hs
  nlinarith [norm_nonneg (z-((-1 : ℂ)+I)), sq_nonneg z.re]

theorem exists_harmonic_comparison_base_constant :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ → ℝ,
      HarmonicOnNhd u (ball ((-1 : ℂ)+I) (5/4 : ℝ)) →
      (∀ z ∈ ball ((-1 : ℂ)+I) (5/4 : ℝ), 0 ≤ u z) → u I ≤ C*u (-1) := by
  let K : Set ℂ := {I, -1}
  have hK : IsCompact K := (isCompact_singleton : IsCompact ({(-1 : ℂ)} : Set ℂ)).insert I
  have hI : I ∈ ball ((-1 : ℂ)+I) (5/4 : ℝ) := by
    rw [mem_ball_iff_norm, show I-((-1 : ℂ)+I)=1 by ring, norm_one]
    norm_num
  have hm : (-1 : ℂ) ∈ ball ((-1 : ℂ)+I) (5/4 : ℝ) := by
    rw [mem_ball_iff_norm, show (-1 : ℂ)-((-1 : ℂ)+I) = -I by ring, norm_neg, norm_I]
    norm_num
  have hsub : K ⊆ ball ((-1 : ℂ)+I) (5/4 : ℝ) := by
    intro z hz
    rcases hz with rfl | hz
    · exact hI
    · exact hz ▸ hm
  obtain ⟨C, hC, hcomp⟩ := hK.harnack_inequality isOpen_ball
    (convex_ball ((-1 : ℂ)+I) (5/4 : ℝ)).isPreconnected hsub
  exact ⟨C, hC, fun u hu hnonneg => hcomp u hu hnonneg I (by simp [K]) (-1) (by simp [K])⟩

theorem exists_originalGreen_le_martin_at_I {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
    (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
    (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
    (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E) {kappa G : ℝ} (hk : 0 < kappa)
    (hden : ENNReal.ofReal kappa ≤ volume (E ∩ Ioo (-1) 1))
    (hG : ∀ n, (∑ j : Fin n, ((D n).right j-(D n).left j)) ≤ G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → (p : ℂ) ∈ (realCarrier E)ᶜ →
      originalDenjoyGreen D p I ≤ C*infiniteMartin D (p : ℂ) := by
  obtain ⟨C, hC, hcomp⟩ := exists_harmonic_comparison_base_constant
  have hm : ((-1 : ℝ) : ℂ) ∈ (realCarrier E)ᶜ := by
    intro h
    have h0 := hmin.2 h.2
    norm_num at h0
  refine ⟨4*C, by positivity, fun p hp0 hp => ?_⟩
  have hball : ball ((-1 : ℂ)+I) (5/4 : ℝ) ⊆ (realCarrier E)ᶜ \ {(p : ℂ)} := by
    intro z hz
    refine ⟨fun h => ?_, fun hzp => ?_⟩
    · exact (comparison_ball_real_negative hz h.1).not_ge (hmin.2 h.2)
    · change z = (p : ℂ) at hzp
      have hneg := comparison_ball_real_negative hz (by rw [hzp]; simp)
      rw [hzp, ofReal_re] at hneg
      exact hneg.not_ge hp0
  have hfirst := hcomp (originalDenjoyGreen D p)
    ((harmonicOnNhd_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hden hp).mono hball)
    (fun z _ => originalDenjoyGreen_nonneg enum D labels ha hb hE hmin hk hden p z)
  have hsym := originalDenjoyGreen_symm enum D labels ha hb hE hmin hU hk hden hp hm
  rw [Complex.ofReal_neg, Complex.ofReal_one] at hsym
  rw [hsym] at hfirst
  have hsecond := originalGreen_negative_one_le_four_martin enum D labels ha hb hE hmin hU hk hden hG hp hp0
  have hmul := mul_le_mul_of_nonneg_left hsecond hC
  nlinarith

#print axioms comparison_ball_real_negative
#print axioms exists_harmonic_comparison_base_constant
#print axioms exists_originalGreen_le_martin_at_I

end Cantor.InverseSpectral.InfiniteAbel
