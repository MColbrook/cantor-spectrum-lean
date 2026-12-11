module

public import Cantor.InverseSpectral.EndpointProduct.Primitive
public import Cantor.InverseSpectral.Realization.FiniteBandLimit

/-! # Summable-width bounds for the actual endpoint logarithms

Both the real normalization and the complex gap integral have bounds by a
constant times the physical gap width. These support the corrected
expansion/total-length approximation without a coordinatewise majorant.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.EndpointProduct

open Complex MeasureTheory Set TauCeti Filter Topology
open Cantor.InverseSpectral.Realization
open scoped BigOperators

theorem abs_realSubtraction_deriv_le_one (t : ℝ) : |t/(1+t^2)|≤1 := by
  rw [abs_div,abs_of_pos (by positivity : 0<1+t^2)]
  apply (div_le_one (by positivity : 0<1+t^2)).mpr
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (t-1),sq_nonneg (t+1)]

theorem realSubtractionPrimitive_width_bound {a b : ℝ} (hab : a≤b) :
    ‖realSubtractionPrimitive b-realSubtractionPrimitive a‖≤b-a := by
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _=>(hasDerivAt_realSubtractionPrimitive t).hasDerivWithinAt)
    (fun t _=>by simpa only [Real.norm_eq_abs] using abs_realSubtraction_deriv_le_one t)
    (mem_univ a) (mem_univ b)
  simpa only [one_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] using h

def kernelBound (z : ℂ) : ℝ := z.im⁻¹+1

theorem kernelBound_pos {z : ℂ} (hz : 0<z.im) : 0<kernelBound z := by
  exact add_pos (inv_pos.mpr hz) (by norm_num)

theorem norm_subtractedResolventKernel_le_bound {z : ℂ} (hz : 0<z.im) (t : ℝ) :
    ‖subtractedResolventKernel z t‖≤kernelBound z := by
  have hn : z.im≤‖(t:ℂ)-z‖ := by
    simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,abs_of_pos hz]
      using Complex.abs_im_le_norm ((t:ℂ)-z)
  have hnorm : 0<‖(t:ℂ)-z‖ := hz.trans_le hn
  have hi : ‖((t:ℂ)-z)⁻¹‖≤z.im⁻¹ := by
    rw [norm_inv]
    exact (inv_le_inv₀ hnorm hz).mpr hn
  have hs : ‖(t:ℂ)/(1+(t:ℂ)^2)‖≤1 := by
    have he : (t:ℂ)/(1+(t:ℂ)^2)=((t/(1+t^2):ℝ):ℂ) := by push_cast;rfl
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    exact abs_realSubtraction_deriv_le_one t
  rw [subtractedResolventKernel_def]
  exact (norm_sub_le _ _).trans (add_le_add hi hs)

theorem intervalKreinLog_width_bound {a b : ℝ} (hab : a≤b) {z : ℂ} (hz : 0<z.im) :
    ‖intervalKreinLog a b z‖≤kernelBound z*(b-a) := by
  rw [intervalKreinLog,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hab]
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t _=>norm_subtractedResolventKernel_le_bound hz t) (a:=a) (b:=b))

theorem tendsto_intervalKreinLog {a b : ℝ} {aN bN : ℕ→ℝ}
    (hab : a≤b) (hN : ∀N,aN N≤bN N)
    (ha : Tendsto aN atTop (𝓝 a)) (hb : Tendsto bN atTop (𝓝 b))
    {z : ℂ} (hz : 0<z.im) :
    Tendsto (fun N=>intervalKreinLog (aN N) (bN N) z) atTop (𝓝 (intervalKreinLog a b z)) := by
  have hcont : Continuous (intervalPrimitive z) :=
    continuous_iff_continuousAt.mpr (fun t=>(hasDerivAt_intervalPrimitive hz t).continuousAt)
  have h := (hcont.continuousAt.tendsto.comp hb).sub (hcont.continuousAt.tendsto.comp ha)
  have he (x y : ℝ) (hxy : x≤y) : intervalKreinLog x y z=intervalPrimitive z y-intervalPrimitive z x := by
    rw [intervalKreinLog_eq_log hxy hz]
    simp only [intervalPrimitive,Complex.ofReal_sub]
    ring
  simp_rw [←he _ _ hab] at h
  exact h.congr (fun N=>(he _ _ (hN N)).symm)

theorem summable_realSubtractionPrimitive {ι : Type*} (a b : ι→ℝ)
    (hab : ∀j,a j≤b j) (hs : Summable (fun j=>b j-a j)) :
    Summable (fun j=>realSubtractionPrimitive (b j)-realSubtractionPrimitive (a j)) :=
  hs.of_norm_bounded (fun j=>realSubtractionPrimitive_width_bound (hab j))

theorem summable_intervalKreinLog {ι : Type*} (a b : ι→ℝ)
    (hab : ∀j,a j≤b j) (hs : Summable (fun j=>b j-a j))
    {z : ℂ} (hz : 0<z.im) : Summable (fun j=>intervalKreinLog (a j) (b j) z) :=
  (hs.mul_left (kernelBound z)).of_norm_bounded (fun j=>intervalKreinLog_width_bound (hab j) hz)

#print axioms realSubtractionPrimitive_width_bound
#print axioms intervalKreinLog_width_bound
#print axioms tendsto_intervalKreinLog
#print axioms summable_intervalKreinLog

end Cantor.InverseSpectral.EndpointProduct
