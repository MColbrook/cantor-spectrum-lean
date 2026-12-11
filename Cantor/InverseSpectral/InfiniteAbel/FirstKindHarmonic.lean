module

public import Cantor.InverseSpectral.InfiniteAbel.FirstKindInfinity
public import Cantor.InverseSpectral.Realization.AbelianBandDerivative
public import Cantor.InverseSpectral.Realization.Boundary.EvenImaginaryReflection
public import Cantor.InverseSpectral.Realization.Boundary.HomogeneousDecay
public import Cantor.Operators.FiniteBandSigns
import all Mathlib.Basic.Complex.Basic

/-! # Actual first-kind harmonic functions on the finite Denjoy domain

The imaginary part of each genuine first-kind primitive is folded evenly.
On a gap or the negative axis its real boundary part is constant. The
checked Schwarz-reflection theorem therefore proves harmonicity through
those intervals. On spectral bands its imaginary boundary part is constant.
No Dirichlet solution, harmonic measure or inverse-map property is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter MeasureTheory Set TauCeti UpperHalfPlane InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ComplexConjugate

variable {N : ℕ} (D : FiniteGapData N)

def firstKindExtension (i : ℕ) : ℂ→ℂ := extendFrom upperHalfPlaneSet (D.abelianPrimitive i)

theorem firstKindExtension_eq (i : ℕ) {z : ℂ} (hz : 0<z.im) :
    D.firstKindExtension i z=D.abelianPrimitive i z :=
  extendFrom_extends
    (fun z hz=>(D.hasDerivAt_abelianPrimitive i hz).continuousAt.continuousWithinAt) z hz

@[simp] theorem firstKindExtension_ofReal (i : ℕ) (x : ℝ) :
    D.firstKindExtension i (x:ℂ)=D.firstKindBoundary i x := rfl

theorem differentiableOn_firstKindExtension (i : ℕ) :
    DifferentiableOn ℂ (D.firstKindExtension i) upperHalfPlaneSet := by
  intro z hz
  apply (D.hasDerivAt_abelianPrimitive i hz).differentiableAt.differentiableWithinAt.congr
  · intro w hw
    exact D.firstKindExtension_eq i hw
  · exact D.firstKindExtension_eq i hz

theorem hasDerivAt_firstKindBoundary_negative_re_zero (i : ℕ) {x : ℝ} (hx : x<0) :
    HasDerivAt (fun t : ℝ=>(D.firstKindBoundary i t).re) 0 x := by
  have hno : ∀u,D.abelianExponent u≠0 → D.criticalPrevertex u≠x := by
    intro u _ heq
    cases u with
    | none => simp only [criticalPrevertex] at heq;linarith
    | some u =>
      have hpos := (D.left_pos u.1).trans_le (D.criticalPrevertex_some_mem u.1 u.2).1
      rw [heq] at hpos
      linarith
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (D.hasDerivAt_firstKindBoundary i hno)
  have hv : (D.firstKindBoundaryIntegrand i x).re=0 := by
    simp only [firstKindBoundaryIntegrand,←Complex.ofReal_pow,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,D.exp_abelianEdgeAngle_negative_re hx]
    ring
  simpa only [Complex.reCLM_apply,Function.comp_def,hv] using! h

theorem firstKindBoundary_re_eq_of_negative (i : ℕ) {p q : ℝ} (hpq : p≤q) (hq : q≤0) :
    (D.firstKindBoundary i q).re=(D.firstKindBoundary i p).re := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
    (Complex.continuous_re.comp (D.continuous_firstKindBoundary i)).continuousOn
    (fun x hx=>D.hasDerivAt_firstKindBoundary_negative_re_zero i (hx.2.trans_le hq))
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ=>(0:ℝ)) volume p q)
  exact sub_eq_zero.mp (by simpa only [intervalIntegral.integral_zero,Function.comp_def] using! hftc.symm)

theorem hasDerivAt_firstKindBoundary_band_im_zero (i : ℕ) {x : ℝ} (hx : 0<x)
    (hside : ∀j : Fin N,x<D.left j ∨ D.right j<x) :
    HasDerivAt (fun t : ℝ=>(D.firstKindBoundary i t).im) 0 x := by
  have hno : ∀u,D.abelianExponent u≠0 → D.criticalPrevertex u≠x := by
    intro u _ heq
    cases u with
    | none => simp only [criticalPrevertex] at heq;linarith
    | some u =>
      have hmem := D.criticalPrevertex_some_mem u.1 u.2
      rw [heq] at hmem
      rcases hside u.1 with hlo|hhi <;> linarith [hmem.1,hmem.2]
  have hv : (D.firstKindBoundaryIntegrand i x).im=0 := by
    simp only [firstKindBoundaryIntegrand,←Complex.ofReal_pow,Complex.mul_im,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,D.exp_abelianEdgeAngle_band_im hx.le hside]
    ring
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (D.hasDerivAt_firstKindBoundary i hno)
  simpa only [Complex.imCLM_apply,Function.comp_def,hv] using! h

theorem firstKindBoundary_im_eq_of_band (i : ℕ) {p q : ℝ} (hpq : p≤q)
    (hside : ∀x∈Ioo p q,0<x ∧ ∀j : Fin N,x<D.left j ∨ D.right j<x) :
    (D.firstKindBoundary i q).im=(D.firstKindBoundary i p).im := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
    (Complex.continuous_im.comp (D.continuous_firstKindBoundary i)).continuousOn
    (fun x hx=>D.hasDerivAt_firstKindBoundary_band_im_zero i (hside x hx).1 (hside x hx).2)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ=>(0:ℝ)) volume p q)
  exact sub_eq_zero.mp (by simpa only [intervalIntegral.integral_zero,Function.comp_def] using! hftc.symm)

def firstKindHarmonic (i : ℕ) : ℂ→ℝ := evenImaginaryExtension (D.firstKindExtension i)

theorem continuous_firstKindHarmonic (i : ℕ) : Continuous (D.firstKindHarmonic i) :=
  continuous_evenImaginaryExtension (D.continuousOn_firstKindExtension i)

theorem firstKindHarmonic_ofReal (i : ℕ) (x : ℝ) :
    D.firstKindHarmonic i (x:ℂ)=(D.firstKindBoundary i x).im := by
  simp only [firstKindHarmonic,evenImaginaryExtension,upperFold_of_im_nonneg (by simp :
    0≤(x:ℂ).im),firstKindExtension_ofReal]

theorem harmonicOnNhd_firstKindHarmonic (i : ℕ) :
    HarmonicOnNhd (D.firstKindHarmonic i) (realCarrier D.finiteBands)ᶜ := by
  intro z hz
  by_cases hzim : z.im=0
  · have hband : z.re∉D.finiteBands := fun hx=>hz ⟨hzim,hx⟩
    by_cases hzneg : z.re<0
    · have hM := harmonicOnNhd_evenImaginaryExtension
        (Ω:={w : ℂ|w.re<0}) (isOpen_lt Complex.continuous_re continuous_const)
        (by intro w hw;simpa using hw) (D.continuousOn_firstKindExtension i)
        (D.differentiableOn_firstKindExtension i)
        (u:=(D.firstKindBoundary i 0).re) (by
          intro w hw hwi
          have hwreal : w=(w.re:ℂ) := Complex.ext (by simp) (by simp [hwi])
          rw [hwreal]
          change (D.firstKindBoundary i w.re).re=(D.firstKindBoundary i 0).re
          exact (D.firstKindBoundary_re_eq_of_negative i hw.le le_rfl).symm)
      exact hM z hzneg
    · have hz0 : 0≤z.re := le_of_not_gt hzneg
      have hgap : ∃j : Fin N,z.re∈Ioo (D.left j) (D.right j) := by
        by_contra! hno
        exact hband ⟨hz0,by simpa only [mem_iUnion,not_exists] using hno⟩
      obtain ⟨j,hj⟩ := hgap
      have hM := harmonicOnNhd_evenImaginaryExtension
        (Ω:={w : ℂ|w.re∈Ioo (D.left j) (D.right j)})
        (isOpen_Ioo.preimage Complex.continuous_re)
        (by intro w hw;simpa using hw) (D.continuousOn_firstKindExtension i)
        (D.differentiableOn_firstKindExtension i)
        (u:=(D.firstKindBoundary i (D.left j)).re) (by
          intro w hw hwi
          have hwreal : w=(w.re:ℂ) := Complex.ext (by simp) (by simp [hwi])
          rw [hwreal]
          change (D.firstKindBoundary i w.re).re=(D.firstKindBoundary i (D.left j)).re
          exact D.firstKindBoundary_re_eq_of_gap i j hw.1.le le_rfl hw.2.le)
      exact hM z hj
  · have hM := harmonicOnNhd_evenImaginaryExtension
      (Ω:={w : ℂ|w.im≠0}) (isOpen_ne.preimage Complex.continuous_im)
      (by intro w hw;simpa using hw) (D.continuousOn_firstKindExtension i)
      (D.differentiableOn_firstKindExtension i) (u:=0)
      (by intro w hw hwi;exact False.elim (hw hwi))
    exact hM z hzim

#print axioms firstKindExtension_eq
#print axioms firstKindExtension_ofReal
#print axioms differentiableOn_firstKindExtension
#print axioms hasDerivAt_firstKindBoundary_negative_re_zero
#print axioms firstKindBoundary_re_eq_of_negative
#print axioms hasDerivAt_firstKindBoundary_band_im_zero
#print axioms firstKindBoundary_im_eq_of_band
#print axioms continuous_firstKindHarmonic
#print axioms firstKindHarmonic_ofReal
#print axioms harmonicOnNhd_firstKindHarmonic

end Cantor.InverseSpectral.Realization.FiniteGapData
