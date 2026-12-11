module

public import Cantor.InverseSpectral.CriticalDifferentialBounds

/-! # Uniform interior bounds for the constructed critical primitives

These are actual primitive differences, with constants depending only on
the physical total-gap budget and the distance to the real axis. The
normalization at zero requires a further boundary estimate; it is not
inferred from these interior estimates.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Set
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem norm_criticalDifferential_le_on_halfPlane {G a : ℝ}
    (hG : (∑j : Fin N, (D.right j-D.left j))≤G) (ha : 0<a)
    {z : ℂ} (hz : a≤z.im) :
    ‖D.criticalDifferential z‖≤Real.exp (G/(2*a))/(2*Real.sqrt a) := by
  have hG0 : 0≤G := (Finset.sum_nonneg (fun j _ => sub_nonneg.mpr (D.width_pos j).le)).trans hG
  have hz0 : 0<z.im := ha.trans_le hz
  have hn : a≤‖z‖ := hz.trans ((le_abs_self z.im).trans (Complex.abs_im_le_norm z))
  have he : Real.exp (G/(2*z.im))≤Real.exp (G/(2*a)) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_left hG0 (by positivity) (by linarith)
  have hs : 2*Real.sqrt a≤2*Real.sqrt ‖z‖ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn) (by norm_num)
  exact (D.norm_criticalDifferential_le_gap_budget hz0 hG).trans
    ((div_le_div_of_nonneg_right he (by positivity)).trans
      (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hs))

theorem norm_quasimomentumPrimitive_sub_le {G a : ℝ}
    (hG : (∑j : Fin N, (D.right j-D.left j))≤G) (ha : 0<a)
    {z w : ℂ} (hz : a≤z.im) (hw : a≤w.im) :
    ‖D.quasimomentumPrimitive z-D.quasimomentumPrimitive w‖≤
      (Real.exp (G/(2*a))/(2*Real.sqrt a))*‖z-w‖ := by
  exact (convex_halfSpace_im_ge a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun q hq => (D.hasDerivAt_quasimomentumPrimitive (ha.trans_le hq)).hasDerivWithinAt)
    (fun q hq => D.norm_criticalDifferential_le_on_halfPlane hG ha hq) hw hz

@[simp] theorem quasimomentumPrimitive_I : D.quasimomentumPrimitive I=0 := by
  simp [quasimomentumPrimitive,Complex.wedgeIntegral]

theorem norm_quasimomentumPrimitive_le {G a : ℝ}
    (hG : (∑j : Fin N, (D.right j-D.left j))≤G) (ha : 0<a) (ha1 : a≤1)
    {z : ℂ} (hz : a≤z.im) :
    ‖D.quasimomentumPrimitive z‖≤
      (Real.exp (G/(2*a))/(2*Real.sqrt a))*‖z-I‖ := by
  simpa only [D.quasimomentumPrimitive_I,sub_zero] using
    D.norm_quasimomentumPrimitive_sub_le hG ha hz (by simpa using ha1 : a≤I.im)

#print axioms norm_criticalDifferential_le_on_halfPlane
#print axioms norm_quasimomentumPrimitive_sub_le
#print axioms quasimomentumPrimitive_I
#print axioms norm_quasimomentumPrimitive_le

end Cantor.InverseSpectral.Realization.FiniteGapData
