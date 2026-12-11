module

public import Cantor.InverseSpectral.Realization.AngularWeyl
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # The actual all-lower-endpoint initial divisor and Weyl square root

The original Abel primitive starts at zero, so its physical inverse orbit
starts at the lower endpoints with zero divisor velocity. The discriminant
square root is constructed by the genuine complex logarithm.
-/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization

open scoped BigOperators

def positiveWeylRoot (w : ℂ) : ℂ := Complex.I*Complex.exp (Complex.log w/2)

theorem positiveWeylRoot_sq {w : ℂ} (hw : w≠0) : (positiveWeylRoot w)^2 = -w := by
  have he : (Complex.exp (Complex.log w/2))^2=w := by
    rw [pow_two,← Complex.exp_add]
    convert Complex.exp_log hw using 1
    congr 1
    ring
  rw [positiveWeylRoot,mul_pow,Complex.I_sq,he]
  ring

theorem positiveWeylRoot_im_pos {w : ℂ} (hw : 0<w.im) : 0<(positiveWeylRoot w).im := by
  have hlo := Complex.neg_pi_lt_arg w
  have hhi : w.arg<Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hw.ne')
  have hcos : 0<Real.cos (w.arg/2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have hi : (positiveWeylRoot w).im =
      Real.exp ((Complex.log w).re/2)*Real.cos (w.arg/2) := by
    norm_num [positiveWeylRoot,Complex.mul_im,Complex.exp_re,Complex.div_re,
      Complex.div_im,Complex.log_im]
  rw [hi]
  exact mul_pos (Real.exp_pos _) hcos

namespace FiniteGapData

variable {N : ℕ} (D : FiniteGapData N)

theorem angleOrbit_zero : D.angleOrbit 0=0 := by
  apply D.abelHomeomorph.injective
  rw [D.abelHomeomorph_apply,D.abelHomeomorph_apply]
  rw [angleOrbit,zero_smul,D.abelMap_inverse]
  ext i
  simp [abelMap]

theorem divisor_zero (j : Fin N) : D.divisor 0 j=D.left j := by
  rw [divisor,D.angleOrbit_zero]
  simp [node]

theorem greenNumeratorDerivative_zero (z : ℂ) : D.greenNumeratorDerivative z 0=0 := by
  rw [D.greenNumeratorDerivative_eq_angular,D.angleOrbit_zero]
  simp [angularGreenNumeratorDerivative,divisorVelocity]

theorem complexCurve_ne_zero {z : ℂ} (hz : z.im≠0) : D.complexCurve z≠0 := by
  rw [D.complexCurve_eq_prod]
  apply mul_ne_zero
  · intro h
    exact hz (by simp [h])
  · apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact mul_ne_zero (complex_sub_ofReal_ne_zero hz _) (complex_sub_ofReal_ne_zero hz _)

def initialRational (z : ℂ) : ℂ := D.complexCurve z/(D.greenNumerator z 0)^2

theorem initialRational_eq_prod {z : ℂ} (hz : z.im≠0) :
    D.initialRational z=z*∏j : Fin N, ((z-(D.right j : ℂ))/(z-(D.left j : ℂ))) := by
  rw [initialRational,D.complexCurve_eq_prod,D.greenNumerator_eq_prod]
  simp_rw [D.divisor_zero]
  rw [Finset.prod_mul_distrib,Finset.prod_div_distrib]
  have hA : (∏j : Fin N, (z-(D.left j : ℂ)))≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => complex_sub_ofReal_ne_zero hz _)
  field_simp

theorem initialRational_ne_zero {z : ℂ} (hz : z.im≠0) : D.initialRational z≠0 :=
  div_ne_zero (D.complexCurve_ne_zero hz) (pow_ne_zero _ (D.greenNumerator_ne_zero hz 0))

def initialWeylValue (z : ℂ) : ℂ := positiveWeylRoot (D.initialRational z)

def initialDiscriminant (z : ℂ) : ℂ := 2*D.greenNumerator z 0*D.initialWeylValue z

theorem initialWeylValue_sq {z : ℂ} (hz : z.im≠0) :
    (D.initialWeylValue z)^2 = -D.complexCurve z/(D.greenNumerator z 0)^2 := by
  simpa only [initialWeylValue,initialRational,neg_div] using
    positiveWeylRoot_sq (D.initialRational_ne_zero hz)

theorem initialDiscriminant_sq {z : ℂ} (hz : z.im≠0) :
    (D.initialDiscriminant z)^2 = -4*D.complexCurve z := by
  have h := D.initialWeylValue_sq hz
  unfold initialDiscriminant
  rw [mul_pow,mul_pow,h]
  field_simp [D.greenNumerator_ne_zero hz 0]
  ring

theorem weylCoefficient_initialDiscriminant_zero {z : ℂ} (hz : z.im≠0) :
    D.weylCoefficient z (D.initialDiscriminant z) 0=D.initialWeylValue z := by
  rw [weylCoefficient,D.greenNumeratorDerivative_zero,zero_add,initialDiscriminant]
  field_simp [D.greenNumerator_ne_zero hz 0]

theorem weylCoefficient_neg_initialDiscriminant_zero {z : ℂ} (hz : z.im≠0) :
    D.weylCoefficient z (-D.initialDiscriminant z) 0 = -D.initialWeylValue z := by
  rw [weylCoefficient,D.greenNumeratorDerivative_zero,zero_add,initialDiscriminant]
  field_simp [D.greenNumerator_ne_zero hz 0]

#print axioms angleOrbit_zero
#print axioms divisor_zero
#print axioms greenNumeratorDerivative_zero
#print axioms complexCurve_ne_zero
#print axioms initialRational_eq_prod
#print axioms initialRational_ne_zero
#print axioms initialWeylValue_sq
#print axioms initialDiscriminant_sq
#print axioms weylCoefficient_initialDiscriminant_zero
#print axioms weylCoefficient_neg_initialDiscriminant_zero

end FiniteGapData

#print axioms positiveWeylRoot_sq
#print axioms positiveWeylRoot_im_pos

end Cantor.InverseSpectral.Realization
