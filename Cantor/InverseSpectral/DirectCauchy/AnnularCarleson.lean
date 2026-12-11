module

public import Cantor.InverseSpectral.DirectCauchy.AnnularHarnack

/-! # A genuine uniform comparison on the full Denjoy annulus

Ordinary Harnack compares the fixed upper compact core. Close to the
real line, the proved local Carleson estimate moves the comparison to
that core. Reflection symmetry then covers the lower half-annulus.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Metric Set TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped ComplexConjugate

theorem exists_uniform_denjoy_annular_comparison :
    ∃C : ℝ, 1 ≤ C ∧ ∀K : Set ℝ, IsClosed K → ∀u : ℂ → ℝ,
      HarmonicOnNhd u ({z : ℂ | (1/4 : ℝ) < ‖z‖ ∧ ‖z‖ < 4} \ realCarrier K) →
      ContinuousOn u {z : ℂ | (1/4 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 4} →
      (∀z, (1/4 : ℝ) ≤ ‖z‖ → ‖z‖ ≤ 4 → 0 ≤ u z) →
      (∀z ∈ {z : ℂ | (1/4 : ℝ) < ‖z‖ ∧ ‖z‖ < 4} ∩ realCarrier K, u z = 0) →
      (∀z, (1/4 : ℝ) ≤ ‖z‖ → ‖z‖ ≤ 4 → u (conj z) = u z) →
      ∀z, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → u z ≤ C*u (2*I) := by
  obtain ⟨C0,hC0,hlocal⟩ := exists_uniform_scaled_denjoy_carleson_bound
  obtain ⟨CH,hCH,hupper⟩ := exists_uniform_annular_upper_comparison
  let C : ℝ := (C0+1)*(CH+1)
  have hC : 1 ≤ C := by dsimp [C]; nlinarith
  have hCHC : CH ≤ C := by dsimp [C]; nlinarith
  have hprodC : C0*CH ≤ C := by dsimp [C]; nlinarith
  have hC00 : 0 ≤ C0 := by linarith
  have hradius : (2 : ℝ)*(1/8)=1/4 := by norm_num
  refine ⟨C,hC,?_⟩
  intro K hK u hu huc hn hz hsym
  have hnref : 0 ≤ u (2*I) := hn _ (by norm_num [norm_mul]) (by norm_num [norm_mul])
  have huH : HarmonicOnNhd u {z : ℂ | 0 < z.im ∧ (1/4 : ℝ) < ‖z‖ ∧ ‖z‖ < 4} := by
    intro z h
    exact hu z ⟨h.2,fun hc => h.1.ne' hc.1⟩
  have hcomp (z : ℂ) (h : z ∈ annularUpperCompact) : u z ≤ CH*u (2*I) :=
    hupper u huH (fun z _ h1 h2 => hn z h1.le h2.le) z h
  have hup (z : ℂ) (hzi : 0 ≤ z.im) (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2) :
      u z ≤ C*u (2*I) := by
    by_cases hhigh : (1/16 : ℝ) ≤ z.im
    · have hKz : z ∈ annularUpperCompact := by
        refine ⟨⟨?_,?_⟩,hhigh⟩
        · rw [mem_closedBall_zero_iff]; linarith
        · change (3/4 : ℝ) ≤ ‖z‖; linarith
      exact (hcomp z hKz).trans (mul_le_mul_of_nonneg_right hCHC hnref)
    have hy : z.im ≤ (1/16 : ℝ) := (lt_of_not_ge hhigh).le
    have hx : (3/4 : ℝ) ≤ |z.re| := by
      have h := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_nonneg hzi] at h
      linarith
    have hx2 : |z.re| ≤ 2 := (abs_re_le_norm z).trans h2
    have hball (w : ℂ) (hw : w ∈ closedBall (z.re : ℂ) (1/4)) :
        (1/4 : ℝ) < ‖w‖ ∧ ‖w‖ < 4 := by
      have hd : ‖w-(z.re : ℂ)‖ ≤ (1/4 : ℝ) := by
        simpa only [mem_closedBall,dist_eq_norm] using hw
      have hc : ‖(z.re : ℂ)‖ = |z.re| := by simp
      have ht := norm_add_le (w-(z.re : ℂ)) (z.re : ℂ)
      rw [sub_add_cancel,hc] at ht
      have hl := norm_add_le ((z.re : ℂ)-w) w
      rw [sub_add_cancel,norm_sub_rev,hc] at hl
      constructor <;> linarith
    have huB : HarmonicOnNhd u (ball (z.re : ℂ) (2*(1/8 : ℝ)) \ realCarrier K) := by
      apply hu.mono
      intro w hw
      refine ⟨hball w ?_,hw.2⟩
      exact ball_subset_closedBall (by simpa only [hradius] using! hw.1)
    have hcB : ContinuousOn u (closedBall (z.re : ℂ) (2*(1/8 : ℝ))) :=
      huc.mono (fun w hw =>
        let h := hball w (by simpa only [hradius] using! hw); ⟨h.1.le,h.2.le⟩)
    have hnB (w : ℂ) (hw : w ∈ closedBall (z.re : ℂ) (2*(1/8 : ℝ))) : 0 ≤ u w := by
      have h := hball w (by simpa only [hradius] using! hw)
      exact hn w h.1.le h.2.le
    have hzB (w : ℂ) (hw : w ∈ ball (z.re : ℂ) (2*(1/8 : ℝ)) ∩ realCarrier K) : u w=0 :=
      hz w ⟨hball w (ball_subset_closedBall (by simpa only [hradius] using! hw.1)),hw.2⟩
    have hsB (w : ℂ) (hw : w ∈ closedBall (z.re : ℂ) (2*(1/8 : ℝ))) : u (conj w)=u w := by
      have h := hball w (by simpa only [hradius] using! hw)
      exact hsym w h.1.le h.2.le
    have hzclose : z ∈ closedBall (z.re : ℂ) ((1/8 : ℝ)/2) := by
      have heq : z-(z.re : ℂ)=(z.im : ℂ)*I := by apply Complex.ext <;> simp
      rw [mem_closedBall,dist_eq_norm,heq,norm_mul,norm_I,mul_one,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hzi]
      linarith
    have hloc := hlocal K hK z.re (1/8) (by norm_num) u huB hcB hnB hzB hsB z hzclose
    let a : ℂ := (z.re : ℂ)+(1/8 : ℝ) • I
    have haCore : a ∈ annularUpperCompact := by
      have han : ‖a‖ ≤ 2+1/8 := by
        calc
          _ ≤ ‖(z.re : ℂ)‖+‖(1/8 : ℝ) • I‖ := norm_add_le _ _
          _ = |z.re|+1/8 := by simp [norm_smul]
          _ ≤ _ := by linarith
      have har : |z.re| ≤ ‖a‖ := by simpa [a] using abs_re_le_norm a
      refine ⟨⟨?_,?_⟩,?_⟩
      · rw [mem_closedBall_zero_iff]; linarith
      · change (3/4 : ℝ) ≤ ‖a‖; linarith
      · change (1/16 : ℝ) ≤ ((z.re : ℂ)+(1/8 : ℝ) • I).im
        norm_num [Complex.smul_im,smul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (hcomp a haCore) hC00
    have hloc' : u z ≤ C0*u a := hloc
    exact (hloc'.trans h).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hprodC hnref)
  intro z h1 h2
  by_cases hzi : 0 ≤ z.im
  · exact hup z hzi h1 h2
  · have him : 0 ≤ (conj z).im := by simp; linarith [lt_of_not_ge hzi]
    have h1' : 1 ≤ ‖conj z‖ := by simpa using h1
    have h2' : ‖conj z‖ ≤ 2 := by simpa using h2
    rw [← hsym z (by linarith) (by linarith)]
    exact hup (conj z) him h1' h2'

#print axioms exists_uniform_denjoy_annular_comparison

end Cantor.InverseSpectral.DirectCauchy
