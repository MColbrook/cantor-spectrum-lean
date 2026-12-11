module

public import Cantor.Operators.FiniteCoefficientSpectralAC
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import all Mathlib.Basic.Complex.Basic

/-!
# The actual scalar spectral Carathéodory function and its analytic facts

The diagonal PVM is the actual canonical spectral measure. Its actual Cauchy
transform supplies holomorphy and positivity, and the proved resolvent spectral
identity gives exact equality with i⟨v,R(z)v⟩ after Cayley substitution.
Thus the final AC adapter requires no supplied analyticity or Pick hypothesis
for the scalar resolvent itself.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Complex MeasureTheory Metric Set TauCeti
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def scalarResolventDisk (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (v : H) (w : ℂ) : ℂ :=
  -I*resolventTransform ((A.spectralPVM hA).diag v) (cayleyFromDisk w)

theorem scalarResolventDisk_differentiableOn (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (v : H) :
    DifferentiableOn ℂ (scalarResolventDisk A hA v) (ball 0 1) := by
  have hhol : DifferentiableOn ℂ (resolventTransform ((A.spectralPVM hA).diag v))
      UpperHalfPlane.upperHalfPlaneSet :=
    (analyticOnNhd_resolventTransform_setOf_im_pos (μ := (A.spectralPVM hA).diag v)).differentiableOn
  convert! hhol.comp_I_mul_one_add_div_one_sub.const_mul (-I) using 1

theorem scalarResolventDisk_re_nonneg (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (v : H)
    (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) : 0 ≤ (scalarResolventDisk A hA v w).re := by
  let mu := (A.spectralPVM hA).diag v
  have hz : 0 < (cayleyFromDisk w).im :=
    bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw
  have him : 0 ≤ (resolventTransform mu (cayleyFromDisk w)).im := by
    by_cases hzero : mu=0
    · simp [hzero,resolventTransform_apply]
    · exact (im_resolventTransform_pos (μ := mu) hzero hz).le
  simpa [scalarResolventDisk,mu,Complex.mul_re] using him

theorem scalarResolventDisk_value (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (v : H)
    (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    scalarResolventDisk A hA v ((z-I)/(z+I))=I*⟪v,A.resolvent z v⟫_ℂ := by
  have hzpos : 0 < z.im := hz
  have hzI : z+I ≠ 0 := by
    intro heq
    have him := congrArg Complex.im heq
    simp only [Complex.add_im,Complex.I_im,Complex.zero_im] at him
    linarith
  have hC : cayleyFromDisk ((z-I)/(z+I))=z :=
    I_mul_one_add_sub_I_div_add_I_div_one_sub hzI
  rw [scalarResolventDisk,hC,← hA.neg_inner_resolvent_apply_eq_resolventTransform
    (hA.mem_resolventSet_of_im_ne_zero (ne_of_gt hz)) v]
  ring

theorem spectralPVM_diag_ac_of_resolvent_finite_coefficients
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (v : H)
    {ι : Type*} [Fintype ι] (G a : ι → ℂ → ℂ)
    (hG : ∀ i, DifferentiableOn ℂ (G i) (ball 0 1))
    (ha : ∀ i, Continuous (a i)) (C : ι → ℝ)
    (hGmoment : ∀ i r, 0 ≤ r → r < 1 →
      Real.circleAverage (fun w => ‖G i w‖^(4/3:ℝ)) 0 r ≤ C i)
    (hdecomp : ∀ w ∈ ball (0:ℂ) 1,
      scalarResolventDisk A hA v w=∑ i : ι, a i (cayleyFromDisk w)*G i w) :
    (A.spectralPVM hA).diag v ≪ (volume:Measure ℝ) :=
  spectralPVM_diag_ac_of_finite_cayley_coefficients A hA v G a
    (scalarResolventDisk_differentiableOn A hA v) (scalarResolventDisk_re_nonneg A hA v)
    hG ha C hGmoment hdecomp (scalarResolventDisk_value A hA v)

/-- A physical upper-half-plane Green expansion suffices: the disk scalar
function and its analyticity, positivity and spectral identity are automatic.
The coefficients may be any globally continuous complex-energy functions. -/
theorem spectralPVM_diag_ac_of_upperHalfPlane_decomposition
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (v : H)
    {ι : Type*} [Fintype ι] (G a : ι → ℂ → ℂ)
    (hG : ∀ i, DifferentiableOn ℂ (G i) (ball 0 1))
    (ha : ∀ i, Continuous (a i)) (C : ι → ℝ)
    (hGmoment : ∀ i r, 0 ≤ r → r < 1 →
      Real.circleAverage (fun w => ‖G i w‖^(4/3:ℝ)) 0 r ≤ C i)
    (hdecomp : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      -⟪v,A.resolvent z v⟫_ℂ =
        ∑ i : ι, a i z*G i ((z-I)/(z+I))) :
    (A.spectralPVM hA).diag v ≪ (volume:Measure ℝ) := by
  apply spectralPVM_diag_ac_of_resolvent_finite_coefficients A hA v G
    (fun i z => -I*a i z) hG (fun i => (ha i).const_mul _) C hGmoment
  intro w hw
  have hz : cayleyFromDisk w ∈ UpperHalfPlane.upperHalfPlaneSet :=
    bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw
  have hw1 : w ≠ 1 := by rintro rfl; simp at hw
  have hinv : (cayleyFromDisk w-I)/(cayleyFromDisk w+I)=w :=
    sub_I_div_add_I_I_mul_one_add_div_one_sub hw1
  have h := hdecomp _ hz
  rw [hinv] at h
  rw [scalarResolventDisk,← hA.neg_inner_resolvent_apply_eq_resolventTransform
    (hA.mem_resolventSet_of_im_ne_zero (ne_of_gt hz)) v,h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Cantor.Operators

#print axioms Cantor.Operators.scalarResolventDisk_differentiableOn
#print axioms Cantor.Operators.scalarResolventDisk_re_nonneg
#print axioms Cantor.Operators.scalarResolventDisk_value
#print axioms Cantor.Operators.spectralPVM_diag_ac_of_resolvent_finite_coefficients
#print axioms Cantor.Operators.spectralPVM_diag_ac_of_upperHalfPlane_decomposition
