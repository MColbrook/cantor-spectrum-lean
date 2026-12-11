module

public import Cantor.InverseSpectral.FinitePickCapacity
public import Cantor.InverseSpectral.CriticalPrimitiveBounds

/-! # Uniform bounds for the actual zero-normalized finite spectral maps

The genuine finite Pick measure controls the additive constant. This
completes the boundary-normalization bound that interior derivative
estimates alone do not provide. Every bound depends only on the physical
total-gap budget, independently of the finite gap count and spacing.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set TauCeti MeasureTheory UpperHalfPlane
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem finitePickLift_I_re : (D.finitePickLift I).re=0 := by
  rw [D.finitePickLift_of_re_nonneg (by simp)]
  exact D.finiteExtension_sq_re_zero (by simp)

theorem abs_finitePickLift_constant_le {mu : Measure ℝ} [IsFiniteMeasure mu] {alpha : ℝ}
    (hrep : ∀z∈upperHalfPlaneSet,
      D.finitePickLift z=(alpha:ℂ)+z+resolventTransform mu z) : |alpha|≤mu.real univ := by
  have hi := congrArg Complex.re (hrep I (by simp))
  simp only [D.finitePickLift_I_re,Complex.add_re,Complex.ofReal_re,Complex.I_re,add_zero] at hi
  have heq : alpha= -(resolventTransform mu I).re := by linarith
  rw [heq,abs_neg]
  exact (Complex.abs_re_le_norm _).trans (by
    simpa using (norm_resolventTransform_le (μ:=mu) (z:=I) (by simp)))

theorem norm_finiteQuasimomentum_two_I_le {G : ℝ}
    (hG : (∑j : Fin N, (D.right j-D.left j))≤G) :
    ‖D.finiteQuasimomentum (2*I)‖≤2+G := by
  obtain ⟨mu,alpha,hfinite,hmass,hbudget,hrep⟩ := D.exists_finitePickLift_capacity_representation
  letI : IsFiniteMeasure mu := hfinite
  have ha := D.abs_finitePickLift_constant_le hrep
  have hn := norm_resolventTransform_le (μ:=mu) (z:=1+I) (by simp)
  have hw : ‖(1+I:ℂ)‖≤2 := by
    have h := norm_add_le (1:ℂ) I
    norm_num at h
    exact h
  have hF : ‖D.finitePickLift (1+I)‖≤2+G := by
    rw [hrep (1+I) (by simp)]
    have htriangle := (norm_add_le ((alpha:ℂ)+(1+I)) (resolventTransform mu (1+I))).trans
      (add_le_add (norm_add_le (alpha:ℂ) (1+I)) le_rfl)
    simp only [Complex.norm_real,Real.norm_eq_abs] at htriangle
    simp only [Complex.add_im,Complex.one_im,Complex.I_im,zero_add,abs_one,inv_one,one_mul] at hn
    linarith
  have hsq : (1+I:ℂ)^2=2*I := by norm_num [add_sq]
  rw [D.finitePickLift_of_re_nonneg (by simp),hsq,
    D.finiteQuasimomentumExtension_eq (by norm_num)] at hF
  exact hF

theorem norm_finiteQuasimomentum_I_le {G : ℝ}
    (hG : (∑j : Fin N, (D.right j-D.left j))≤G) :
    ‖D.finiteQuasimomentum I‖≤2+G+Real.exp (G/2)/2 := by
  have hp := D.norm_quasimomentumPrimitive_le hG (a:=1) (by norm_num) le_rfl
    (z:=2*I) (by norm_num)
  norm_num at hp
  have hsub : (2:ℂ)*I-I=I := by ring
  rw [hsub,Complex.norm_I,mul_one] at hp
  have heq : D.finiteQuasimomentum I=
      D.finiteQuasimomentum (2*I)-D.quasimomentumPrimitive (2*I) := by
    simp only [finiteQuasimomentum,D.quasimomentumPrimitive_I]
    ring
  rw [heq]
  exact (norm_sub_le _ _).trans (add_le_add (D.norm_finiteQuasimomentum_two_I_le hG) hp)

theorem norm_quasimomentumBoundary_zero_le {G : ℝ}
    (hG : (∑j : Fin N, (D.right j-D.left j))≤G) :
    ‖D.quasimomentumBoundary 0‖≤2+G+Real.exp (G/2)/2 := by
  have h := D.norm_finiteQuasimomentum_I_le hG
  simpa only [finiteQuasimomentum,D.quasimomentumPrimitive_I,zero_sub,norm_neg] using h

theorem norm_finiteQuasimomentum_le_gap_budget {G a : ℝ}
    (hG : (∑j : Fin N, (D.right j-D.left j))≤G) (ha : 0<a) (ha1 : a≤1)
    {z : ℂ} (hz : a≤z.im) :
    ‖D.finiteQuasimomentum z‖≤
      (Real.exp (G/(2*a))/(2*Real.sqrt a))*‖z-I‖+2+G+Real.exp (G/2)/2 := by
  apply (norm_sub_le _ _).trans
  have hp := D.norm_quasimomentumPrimitive_le hG ha ha1 hz
  have hb := D.norm_quasimomentumBoundary_zero_le hG
  linarith

#print axioms finitePickLift_I_re
#print axioms abs_finitePickLift_constant_le
#print axioms norm_finiteQuasimomentum_two_I_le
#print axioms norm_finiteQuasimomentum_I_le
#print axioms norm_quasimomentumBoundary_zero_le
#print axioms norm_finiteQuasimomentum_le_gap_budget

end Cantor.InverseSpectral.Realization.FiniteGapData
