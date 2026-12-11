module

public import Cantor.InverseSpectral.DirectCauchy.L1CauchyKernel
public import TauCeti.Analysis.Complex.RealDeriv

/-! # The genuine L¹ half-plane Cauchy formula

The canonical TauCeti H² Cauchy proof is reused with attribution, with
its actual L² bound replaced by the proved L¹ bound. Holomorphy of both
the Cauchy transform and its conjugate pullback forces the lower
transform to be constant; its true inverse-height decay forces zero.
Thus the Poisson representation gives the actual Cauchy integral for L¹.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped Topology Real ComplexConjugate

theorem L1_poisson_eq_cauchy_difference {f : ℝ→ℂ} (hf : Integrable f)
    {z : ℂ} (hz : z.im≠0) :
    upperHalfPlanePoissonIntegralFun f z=(2*Real.pi*I)⁻¹*
      ((∫t : ℝ,f t/((t:ℂ)-z))-(∫t : ℝ,f t/((t:ℂ)-conj z))) := by
  have hcz : (conj z).im≠0 := by simpa using hz
  rw [upperHalfPlanePoissonIntegralFun_def,
    ←integral_sub (integrable_div_ofReal_sub hf hz) (integrable_div_ofReal_sub hf hcz),
    ←integral_const_mul]
  congr 1
  funext t
  rw [Complex.real_smul,ofReal_upperHalfPlanePoissonKernel]
  ring

theorem L1_cauchy_integral_lower_eq_zero {f : ℝ→ℂ} (hf : Integrable f)
    (hF : DifferentiableOn ℂ (upperHalfPlanePoissonIntegralFun f) UpperHalfPlane.upperHalfPlaneSet)
    {w : ℂ} (hw : w.im<0) : (∫t : ℝ,f t/((t:ℂ)-w))=0 := by
  let K : ℂ→ℂ := fun z => ∫t : ℝ,f t/((t:ℂ)-z)
  have hK := differentiableOn_L1_cauchy_integral hf
  have hopen : IsOpen {z : ℂ|z.im≠0} := isOpen_ne_fun Complex.continuous_im continuous_const
  have hlow : IsOpen {z : ℂ|z.im<0} := isOpen_lt Complex.continuous_im continuous_const
  have hG : DifferentiableOn ℂ (fun z => K (conj z)) UpperHalfPlane.upperHalfPlaneSet := by
    refine ((hK.mono (fun _ hz => ne_of_gt hz)).sub (hF.const_mul (2*Real.pi*I))).congr ?_
    intro z hz
    simp only [Pi.sub_apply]
    rw [L1_poisson_eq_cauchy_difference hf hz.ne',←mul_assoc,
      mul_inv_cancel₀ (by simp [Real.pi_ne_zero,I_ne_zero]),one_mul]
    dsimp only [K]
    ring
  have hd : EqOn (deriv K) 0 {z : ℂ|z.im<0} := by
    intro z hz
    exact DifferentiableAt.deriv_eq_zero_of_differentiableAt_comp_conj
      ((hK z hz.ne).differentiableAt (hopen.mem_nhds hz.ne))
      ((hG _ (by simpa using hz)).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by simpa using hz)))
  have him (t : ℝ) : (w-(t:ℂ)*I).im=w.im-t := by simp
  have hconst (t : ℝ) (ht : 0≤t) : K w=K (w-(t:ℂ)*I) := by
    apply hlow.is_const_of_deriv_eq_zero (convex_halfSpace_im_lt (r:=0)).isPreconnected
      (hK.mono (fun _ hz => ne_of_lt hz)) hd hw
    change (w-(t:ℂ)*I).im<0
    rw [him]
    linarith
  have hbound (t : ℝ) (ht : 0≤t) :
      ‖K w‖≤(∫s : ℝ,‖f s‖)/(|w.im|+t) := by
    have habs : |(w-(t:ℂ)*I).im|=|w.im|+t := by
      rw [him,abs_of_neg (by linarith),abs_of_neg hw]
      ring
    rw [hconst t ht,←habs]
    exact norm_L1_cauchy_integral_le hf (by rw [him];linarith)
  have hlim : Tendsto (fun t : ℝ => (∫s : ℝ,‖f s‖)/(|w.im|+t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  have hzero : ‖K w‖≤0 := ge_of_tendsto hlim
    ((eventually_ge_atTop (0:ℝ)).mono (fun t ht => hbound t ht))
  exact norm_le_zero_iff.mp hzero

theorem L1_poisson_eq_cauchy_of_holomorphic {f : ℝ→ℂ} (hf : Integrable f)
    (hF : DifferentiableOn ℂ (upperHalfPlanePoissonIntegralFun f) UpperHalfPlane.upperHalfPlaneSet)
    {z : ℂ} (hz : 0<z.im) :
    upperHalfPlanePoissonIntegralFun f z=(2*Real.pi*I)⁻¹*(∫t : ℝ,f t/((t:ℂ)-z)) := by
  rw [L1_poisson_eq_cauchy_difference hf hz.ne',
    L1_cauchy_integral_lower_eq_zero hf hF (w:=conj z) (by simpa using hz),sub_zero]

#print axioms L1_poisson_eq_cauchy_difference
#print axioms L1_cauchy_integral_lower_eq_zero
#print axioms L1_poisson_eq_cauchy_of_holomorphic

end Cantor.InverseSpectral.DirectCauchy
