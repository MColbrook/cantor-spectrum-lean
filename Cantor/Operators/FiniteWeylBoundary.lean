module

public import Cantor.Operators.FiniteBandSigns
public import Cantor.InverseSpectral.Realization.FiniteWeylHardy

/-! # Constructed local real-energy branches of the actual finite Weyl datum -/

@[expose] public noncomputable section

namespace Cantor.Operators

open Complex Set

def principalHalfRoot (w : ℂ) : ℂ := Complex.exp (Complex.log w/2)

theorem principalHalfRoot_sq {w : ℂ} (hw : w≠0) : (principalHalfRoot w)^2=w := by
  rw [principalHalfRoot,pow_two,← Complex.exp_add]
  convert Complex.exp_log hw using 1
  congr 1
  ring

theorem principalHalfRoot_re_pos {w : ℂ} (hw : 0<w.re) : 0<(principalHalfRoot w).re := by
  have hlo := Complex.neg_pi_lt_arg w
  have hhi := Complex.arg_lt_pi_iff.mpr (Or.inl hw.le)
  have hcos : 0<Real.cos (w.arg/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have he : (principalHalfRoot w).re=Real.exp ((Complex.log w).re/2)*Real.cos (w.arg/2) := by
    norm_num [principalHalfRoot,Complex.exp_re,Complex.div_re,Complex.div_im,Complex.log_im]
  rw [he]
  exact mul_pos (Real.exp_pos _) hcos

theorem principalHalfRoot_ofReal_im_zero {r : ℝ} (hr : 0<r) :
    (principalHalfRoot (r:ℂ)).im=0 := by
  have hre := principalHalfRoot_re_pos (by simpa using hr : 0<(r:ℂ).re)
  have hs := congrArg Complex.im (principalHalfRoot_sq (by exact_mod_cast hr.ne' : (r:ℂ)≠0))
  simp only [pow_two,Complex.mul_im,Complex.ofReal_im] at hs
  nlinarith

end Cantor.Operators

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set Cantor.Operators

variable {N : ℕ} (D : FiniteGapData N)

theorem continuous_complexCurve : Continuous D.complexCurve := by
  change Continuous (fun z : ℂ => D.complexCurve z)
  simp_rw [D.complexCurve_eq_prod]
  fun_prop

theorem continuous_initialNumerator : Continuous (fun z : ℂ => D.greenNumerator z 0) := by
  simp_rw [D.greenNumerator_eq_prod,D.divisor_zero]
  fun_prop

theorem continuousAt_initialRational_of_ne_zero {z : ℂ} (hz : D.initialRational z≠0) :
    ContinuousAt D.initialRational z := by
  have hden : (D.greenNumerator z 0)^2≠0 := (div_ne_zero_iff.mp hz).2
  exact D.continuous_complexCurve.continuousAt.div (D.continuous_initialNumerator.continuousAt.pow 2) hden

def negativeWeylBranch (z : ℂ) : ℂ := -principalHalfRoot (-D.initialRational z)

theorem initialWeylValue_eq_negativeBranch {z : ℂ} (hz : 0<z.im)
    (hneg : (D.initialRational z).re<0) : D.initialWeylValue z=D.negativeWeylBranch z := by
  have hR : D.initialRational z≠0 := D.initialRational_ne_zero hz.ne'
  have hp : 0<(principalHalfRoot (-D.initialRational z)).re :=
    principalHalfRoot_re_pos (by simpa using neg_pos.mpr hneg)
  have hs : (D.initialWeylValue z)^2=(-principalHalfRoot (-D.initialRational z))^2 := by
    rw [neg_sq,principalHalfRoot_sq (neg_ne_zero.mpr hR)]
    exact positiveWeylRoot_sq hR
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with heq | heq
  · exact heq
  · have hre := congrArg Complex.re heq
    simp only [neg_neg] at hre
    linarith [D.initialWeylValue_re_neg hz]

theorem continuousAt_negativeWeylBranch {z : ℂ} (hneg : (D.initialRational z).re<0) :
    ContinuousAt D.negativeWeylBranch z := by
  have hR : D.initialRational z≠0 := by intro h; simp [h] at hneg
  have hs : -D.initialRational z∈Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using neg_pos.mpr hneg))
  exact ((((D.continuousAt_initialRational_of_ne_zero hR).neg.clog hs).div_const 2).cexp).neg

theorem negativeWeylBranch_im_zero_real {E : ℝ} (hneg : D.realInitialRational E<0) :
    (D.negativeWeylBranch (E:ℂ)).im=0 := by
  rw [negativeWeylBranch,D.initialRational_ofReal,← Complex.ofReal_neg,Complex.neg_im,
    principalHalfRoot_ofReal_im_zero (neg_pos.mpr hneg),neg_zero]

theorem initialWeylValue_im_pos_real {E : ℝ} (hpos : 0<D.realInitialRational E) :
    0<(D.initialWeylValue (E:ℂ)).im := by
  change 0<(Complex.I*principalHalfRoot (D.initialRational (E:ℂ))).im
  rw [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add]
  exact principalHalfRoot_re_pos (by simpa [D.initialRational_ofReal] using hpos)

theorem continuousAt_initialWeylValue_real {E : ℝ} (hpos : 0<D.realInitialRational E) :
    ContinuousAt D.initialWeylValue (E:ℂ) := by
  have hR : D.initialRational (E:ℂ)≠0 := by
    rw [D.initialRational_ofReal]
    exact_mod_cast hpos.ne'
  have hs : D.initialRational (E:ℂ)∈Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa [D.initialRational_ofReal] using hpos))
  exact ((((D.continuousAt_initialRational_of_ne_zero hR).clog hs).div_const 2).cexp).const_mul I

theorem initialGreenValue_im_pos_real {E : ℝ} (hpos : 0<D.realInitialRational E) :
    0<(D.initialGreenValue (E:ℂ)).im := by
  have hm := D.initialWeylValue_im_pos_real hpos
  have hm0 : D.initialWeylValue (E:ℂ)≠0 := by intro h; simp [h] at hm
  have hnorm : 0<Complex.normSq (2*D.initialWeylValue (E:ℂ)) :=
    Complex.normSq_pos.mpr (mul_ne_zero (by norm_num) hm0)
  rw [initialGreenValue,neg_div,one_div,Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
  apply div_pos _ hnorm
  have he : (2*D.initialWeylValue (E:ℂ)).im=2*(D.initialWeylValue (E:ℂ)).im := by
    norm_num [Complex.mul_im]
  rw [he]
  exact mul_pos (by norm_num) hm

theorem continuousAt_initialGreenValue_real {E : ℝ} (hpos : 0<D.realInitialRational E) :
    ContinuousAt D.initialGreenValue (E:ℂ) := by
  have hm := D.initialWeylValue_im_pos_real hpos
  have hm0 : D.initialWeylValue (E:ℂ)≠0 := by intro h; simp [h] at hm
  exact continuousAt_const.div (continuousAt_const.mul (D.continuousAt_initialWeylValue_real hpos))
    (mul_ne_zero (by norm_num) hm0)

end Cantor.InverseSpectral.Realization.FiniteGapData

#print axioms Cantor.Operators.principalHalfRoot_sq
#print axioms Cantor.Operators.principalHalfRoot_re_pos
#print axioms Cantor.Operators.principalHalfRoot_ofReal_im_zero
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.continuousAt_initialRational_of_ne_zero
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.initialWeylValue_eq_negativeBranch
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.continuousAt_negativeWeylBranch
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.negativeWeylBranch_im_zero_real
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.initialWeylValue_im_pos_real
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.continuousAt_initialWeylValue_real
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.initialGreenValue_im_pos_real
#print axioms Cantor.InverseSpectral.Realization.FiniteGapData.continuousAt_initialGreenValue_real
