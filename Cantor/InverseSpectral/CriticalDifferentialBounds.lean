module

public import Cantor.InverseSpectral.Realization.FiniteQuasimomentum
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Total-gap bounds for the actual critical differential

The bound depends on the physical gap budget and the distance to the real
axis, independently of the number and spacing of the actual finite gaps.
It concerns the genuine normalized critical polynomial differential, not
an independently assigned holomorphic function.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral

open Complex Set
open scoped BigOperators

theorem hasDerivAt_clog_complex_sub_real {z : ℂ} (hz : 0<z.im) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.log (z-(s:ℂ))) (-(z-(t:ℂ))⁻¹) t := by
  have hbase : HasDerivAt (fun s : ℝ => z-(s:ℂ)) (-1) t := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_sub z
  have hslit : z-(t:ℂ)∈Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hz.ne'))
  simpa only [neg_div,one_div] using hbase.clog_real hslit

theorem norm_inverse_complex_sub_real_le {z : ℂ} (hz : 0<z.im) (t : ℝ) :
    ‖(z-(t:ℂ))⁻¹‖≤z.im⁻¹ := by
  have hn : z.im≤‖z-(t:ℂ)‖ := by
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero,abs_of_pos hz]
      using Complex.abs_im_le_norm (z-(t:ℂ))
  rw [norm_inv]
  exact (inv_le_inv₀ (hz.trans_le hn) hz).mpr hn

theorem norm_clog_sub_real_sub_le {z : ℂ} (hz : 0<z.im) (a b : ℝ) :
    ‖Complex.log (z-(a:ℂ))-Complex.log (z-(b:ℂ))‖≤z.im⁻¹*|a-b| := by
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hasDerivAt_clog_complex_sub_real hz t).hasDerivWithinAt)
    (fun t _ => by simpa only [norm_neg] using norm_inverse_complex_sub_real_le hz t)
    (mem_univ b) (mem_univ a)
  simpa only [Real.norm_eq_abs] using h

theorem norm_critical_gap_log_le {z : ℂ} (hz : 0<z.im) {a b c : ℝ}
    (hac : a≤c) (hcb : c≤b) :
    ‖Complex.log (z-(c:ℂ))-(Complex.log (z-(a:ℂ))+Complex.log (z-(b:ℂ)))/2‖≤
      (b-a)/(2*z.im) := by
  have heq : Complex.log (z-(c:ℂ))-(Complex.log (z-(a:ℂ))+Complex.log (z-(b:ℂ)))/2=
      ((Complex.log (z-(c:ℂ))-Complex.log (z-(a:ℂ)))+
        (Complex.log (z-(c:ℂ))-Complex.log (z-(b:ℂ))))/2 := by ring
  rw [heq,norm_div]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ (‖Complex.log (z-(c:ℂ))-Complex.log (z-(a:ℂ))‖+
      ‖Complex.log (z-(c:ℂ))-Complex.log (z-(b:ℂ))‖)/2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ ≤ (z.im⁻¹*(c-a)+z.im⁻¹*(b-c))/2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply add_le_add
      · simpa only [abs_of_nonneg (sub_nonneg.mpr hac)] using norm_clog_sub_real_sub_le hz c a
      · simpa only [abs_of_nonpos (sub_nonpos.mpr hcb),neg_sub] using norm_clog_sub_real_sub_le hz c b
    _ = _ := by field_simp; ring

namespace Realization.FiniteGapData

variable {N : ℕ} (D : FiniteGapData N)

theorem criticalDifferentialLog_re_le {z : ℂ} (hz : 0<z.im) :
    (D.criticalDifferentialLog z).re≤ -(Complex.log z).re/2+
      (∑j : Fin N, (D.right j-D.left j))/(2*z.im) := by
  have hsum : (∑j : Fin N, (Complex.log (z-(D.criticalRoot j:ℂ))-
      (Complex.log (z-(D.left j:ℂ))+Complex.log (z-(D.right j:ℂ)))/2)).re≤
      (∑j : Fin N, (D.right j-D.left j))/(2*z.im) := by
    rw [Complex.re_sum,Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    exact (Complex.re_le_norm _).trans
      (norm_critical_gap_log_le hz (D.criticalRoot_mem j).1.le (D.criticalRoot_mem j).2.le)
  simpa [criticalDifferentialLog,Complex.div_re] using add_le_add_left hsum (-(Complex.log z).re/2)

theorem norm_criticalDifferential_le {z : ℂ} (hz : 0<z.im) :
    ‖D.criticalDifferential z‖≤
      Real.exp ((∑j : Fin N, (D.right j-D.left j))/(2*z.im))/(2*Real.sqrt ‖z‖) := by
  have hn : 0<‖z‖ := norm_pos_iff.mpr (by intro h; simpa [h] using hz)
  have hbase : Real.exp (-(Complex.log z).re/2)=(Real.sqrt ‖z‖)⁻¹ := by
    rw [Complex.log_re,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hn,←Real.exp_neg]
    congr 1
    ring
  rw [criticalDifferential,norm_div,Complex.norm_exp]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ Real.exp (-(Complex.log z).re/2+(∑j : Fin N, (D.right j-D.left j))/(2*z.im))/2 :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (D.criticalDifferentialLog_re_le hz)) (by norm_num)
    _ = _ := by rw [Real.exp_add,hbase];ring

theorem norm_criticalDifferential_le_gap_budget {z : ℂ} (hz : 0<z.im)
    {G : ℝ} (hG : (∑j : Fin N, (D.right j-D.left j))≤G) :
    ‖D.criticalDifferential z‖≤Real.exp (G/(2*z.im))/(2*Real.sqrt ‖z‖) := by
  apply (D.norm_criticalDifferential_le hz).trans
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hG (by positivity))) (by positivity)

end Realization.FiniteGapData

#print axioms hasDerivAt_clog_complex_sub_real
#print axioms norm_inverse_complex_sub_real_le
#print axioms norm_clog_sub_real_sub_le
#print axioms norm_critical_gap_log_le
#print axioms Realization.FiniteGapData.criticalDifferentialLog_re_le
#print axioms Realization.FiniteGapData.norm_criticalDifferential_le
#print axioms Realization.FiniteGapData.norm_criticalDifferential_le_gap_budget

end Cantor.InverseSpectral
