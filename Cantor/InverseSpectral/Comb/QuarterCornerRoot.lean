module

public import Cantor.InverseSpectral.Realization.Boundary.ClosedPickExtension
public import Cantor.InverseSpectral.Comb.FiniteNormalization.Asymptotic
import all Mathlib.Basic.Complex.Basic

/-! # The genuine square-root chart at a bounded quarter corner

The continuous closed upper spectral root converts a punctured quarter
disk into a punctured half disk. Both original boundary axes become
the real boundary. The corner remains excluded, so no limit or value
at the corner is a hypothesis.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Complex Filter Metric Set UpperHalfPlane
open Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

def closedQuarterPunctured (R : ℝ) : Set ℂ :=
  {z | ‖z‖ < R ∧ 0 ≤ z.re ∧ 0 ≤ z.im ∧ z ≠ 0}

def openQuarterDisk (R : ℝ) : Set ℂ := {z | ‖z‖ < R ∧ 0 < z.re ∧ 0 < z.im}

def closedUpperPuncturedDisk (r : ℝ) : Set ℂ :=
  {z | ‖z‖ < r ∧ 0 ≤ z.im ∧ z ≠ 0}

def quarterRootPullback (f : ℂ → ℂ) (w : ℂ) : ℂ := f (closedUpperSpectralRoot w)

theorem closedUpperSpectralRoot_sq {w : ℂ} (hw : 0 ≤ w.im) :
    (closedUpperSpectralRoot w)^2 = w := by
  rw [closedUpperSpectralRoot_eq_sqrt hw,Complex.sqrt]
  exact Complex.cpow_nat_inv_pow w (n:=2) (by norm_num)

theorem closedUpperSpectralRoot_coordinates (w : ℂ) :
    0 ≤ (closedUpperSpectralRoot w).re ∧ 0 ≤ (closedUpperSpectralRoot w).im := by
  constructor
  · simpa only [closedUpperSpectralRoot,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,
      Complex.ofReal_im,neg_zero,add_zero] using Real.sqrt_nonneg ((‖w‖+w.re)/2)
  · simpa only [closedUpperSpectralRoot,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,
      Complex.ofReal_re,zero_add] using Real.sqrt_nonneg ((‖w‖-w.re)/2)

theorem root_mem_closedQuarter {R : ℝ} (hR : 0 < R) {w : ℂ}
    (hw : w ∈ closedUpperPuncturedDisk (R^2)) :
    closedUpperSpectralRoot w ∈ closedQuarterPunctured R := by
  have hs := closedUpperSpectralRoot_sq hw.2.1
  have hn := congrArg norm hs
  rw [norm_pow] at hn
  have hnorm : ‖closedUpperSpectralRoot w‖ < R := by
    nlinarith [norm_nonneg (closedUpperSpectralRoot w),hw.1]
  refine ⟨hnorm,(closedUpperSpectralRoot_coordinates w).1,
    (closedUpperSpectralRoot_coordinates w).2,?_⟩
  intro heq
  rw [heq,zero_pow (by decide)] at hs
  exact hw.2.2 hs.symm

theorem closedUpperSpectralRoot_sq_of_quadrant {z : ℂ}
    (hre : 0 ≤ z.re) (him : 0 ≤ z.im) (hz0 : z ≠ 0) :
    closedUpperSpectralRoot (z^2) = z := by
  have hsqim : 0 ≤ (z^2).im := by
    simpa only [pow_two,Complex.mul_im] using
      add_nonneg (mul_nonneg hre him) (mul_nonneg him hre)
  rcases eq_or_lt_of_le hre with hre | hre
  · have hrezero : z.re = 0 := hre.symm
    have himpos : 0 < z.im := by
      apply lt_of_le_of_ne him
      intro heq
      apply hz0
      exact Complex.ext hrezero (by simpa using heq.symm)
    have heq : z = (z.im:ℂ)*I := by apply Complex.ext <;> simp [hrezero]
    have hsq : z^2 = ((-(z.im^2):ℝ):ℂ) := by rw [heq];simp [mul_pow]
    rw [hsq,closedUpperSpectralRoot_negative_square himpos]
    exact heq.symm
  · rw [closedUpperSpectralRoot_eq_spectralPrincipalRoot hsqim (pow_ne_zero 2 hz0)]
    exact spectralPrincipalRoot_sq_of_re_pos hre

theorem continuousOn_quarterRootPullback {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hfc : ContinuousOn f (closedQuarterPunctured R)) :
    ContinuousOn (quarterRootPullback f) (closedUpperPuncturedDisk (R^2)) :=
  hfc.comp continuous_closedUpperSpectralRoot.continuousOn (fun _ hw => root_mem_closedQuarter hR hw)

theorem differentiableOn_quarterRootPullback {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hfd : DifferentiableOn ℂ f (openQuarterDisk R)) :
    DifferentiableOn ℂ (quarterRootPullback f) {w : ℂ | ‖w‖ < R^2 ∧ 0 < w.im} := by
  have hrootd : DifferentiableOn ℂ closedUpperSpectralRoot upperHalfPlaneSet := by
    apply differentiableOn_spectralPrincipalRoot.congr
    intro w hw
    exact closedUpperSpectralRoot_eq_spectralPrincipalRoot hw.le (by intro h;simp [h] at hw)
  apply hfd.comp (hrootd.mono (show {w : ℂ | ‖w‖ < R^2 ∧ 0 < w.im} ⊆ upperHalfPlaneSet from fun _ hw => hw.2))
  intro w hw
  have hw0 : w ≠ 0 := by intro h;simp [h] at hw
  have hclosed := root_mem_closedQuarter hR ⟨hw.1,hw.2.le,hw0⟩
  have hpos := spectralPrincipalRoot_re_im_pos hw.2
  rw [← closedUpperSpectralRoot_eq_spectralPrincipalRoot hw.2.le hw0] at hpos
  exact ⟨hclosed.1,hpos.1,hpos.2⟩

theorem quarterRootPullback_real_boundary {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hfreal : ∀z∈closedQuarterPunctured R,z.im = 0 ∨ z.re = 0 → (f z).im = 0)
    {w : ℂ} (hw : w ∈ closedUpperPuncturedDisk (R^2)) (hwi : w.im = 0) :
    (quarterRootPullback f w).im = 0 := by
  have hmem := root_mem_closedQuarter hR hw
  apply hfreal _ hmem
  have hs := congrArg Complex.im (closedUpperSpectralRoot_sq hw.2.1)
  rw [hwi,pow_two,Complex.mul_im] at hs
  by_cases hre : (closedUpperSpectralRoot w).re = 0
  · exact Or.inr hre
  · left
    have hrpos : 0 < (closedUpperSpectralRoot w).re := lt_of_le_of_ne hmem.2.1 (Ne.symm hre)
    nlinarith [hmem.2.2.1]

theorem quarterRootPullback_bound {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hbound : ∀z∈closedQuarterPunctured R,‖f z‖ ≤ M)
    {w : ℂ} (hw : w ∈ closedUpperPuncturedDisk (R^2)) :
    ‖quarterRootPullback f w‖ ≤ M := hbound _ (root_mem_closedQuarter hR hw)

theorem quarterRootPullback_square {f : ℂ → ℂ} {z : ℂ}
    (hre : 0 ≤ z.re) (him : 0 ≤ z.im) (hz0 : z ≠ 0) :
    quarterRootPullback f (z^2) = f z := by
  rw [quarterRootPullback,closedUpperSpectralRoot_sq_of_quadrant hre him hz0]

#print axioms closedUpperSpectralRoot_sq
#print axioms closedUpperSpectralRoot_coordinates
#print axioms root_mem_closedQuarter
#print axioms closedUpperSpectralRoot_sq_of_quadrant
#print axioms continuousOn_quarterRootPullback
#print axioms differentiableOn_quarterRootPullback
#print axioms quarterRootPullback_real_boundary
#print axioms quarterRootPullback_bound
#print axioms quarterRootPullback_square

end Cantor.InverseSpectral.Comb
