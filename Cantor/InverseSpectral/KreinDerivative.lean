module

public import Cantor.InverseSpectral.IntervalCauchyDerivative
public import Cantor.InverseSpectral.Realization.KreinFunction

/-! # The actual derivative of every Poisson-finite Krein integral

The weighted measure is finite. We differentiate its genuine resolvent
transform, use the exact rational kernel identity, and undo the density
change. No interchange of a derivative and an improper integral is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral

open Complex MeasureTheory Set TauCeti Filter Topology
open Cantor.InverseSpectral.Realization

theorem integrable_inverse_real_sub_complex {mu : Measure ℝ} [IsFiniteMeasure mu]
    {z : ℂ} (hz : z.im≠0) : Integrable (fun t : ℝ => ((t:ℂ)-z)⁻¹) mu := by
  convert (integrable_resolvent_of_im_ne_zero (μ:=mu) hz) using 1
  funext t
  simp only [Complex.resolvent_real_eq_inv]

theorem integrable_inverse_real_sub_complex_sq {mu : Measure ℝ} [IsFiniteMeasure mu]
    {z : ℂ} (hz : z.im≠0) : Integrable (fun t : ℝ => (((t:ℂ)-z)⁻¹)^2) mu := by
  have hb (t : ℝ) : ‖((t:ℂ)-z)⁻¹‖ ≤ |z.im|⁻¹ := by
    simpa only [Complex.resolvent_real_eq_inv] using Complex.norm_resolvent_real_le z t hz
  simpa only [pow_two] using (integrable_inverse_real_sub_complex (mu:=mu) hz).bdd_mul
    (continuous_inverse_real_sub_complex hz).aestronglyMeasurable (ae_of_all _ hb)

theorem weighted_cauchy_square_identity {z : ℂ} (hz : z.im≠0) (t : ℝ) :
    (1+(t:ℂ)^2)*(((t:ℂ)-z)⁻¹)^2 =
      1+2*z*((t:ℂ)-z)⁻¹+(1+z^2)*(((t:ℂ)-z)⁻¹)^2 := by
  field_simp [real_sub_complex_ne_zero hz t]
  ring

theorem weighted_cauchy_square_integrable {mu : Measure ℝ} [IsFiniteMeasure mu]
    {z : ℂ} (hz : z.im≠0) :
    Integrable (fun t : ℝ => (1+(t:ℂ)^2)*(((t:ℂ)-z)⁻¹)^2) mu := by
  have hi := ((integrable_const (1:ℂ)).add
    ((integrable_inverse_real_sub_complex (mu:=mu) hz).const_mul (2*z))).add
    ((integrable_inverse_real_sub_complex_sq (mu:=mu) hz).const_mul (1+z^2))
  exact hi.congr (ae_of_all _ fun t => (weighted_cauchy_square_identity hz t).symm)

theorem integral_weighted_cauchy_square {mu : Measure ℝ} [IsFiniteMeasure mu]
    {z : ℂ} (hz : z.im≠0) :
    (∫ t, (1+(t:ℂ)^2)*(((t:ℂ)-z)⁻¹)^2 ∂mu) =
      (mu.real univ:ℂ)+2*z*resolventTransform mu z+
        (1+z^2)*(∫ t, (((t:ℂ)-z)⁻¹)^2 ∂mu) := by
  simp_rw [weighted_cauchy_square_identity hz]
  have h12 : (∫ t : ℝ, 1+2*z*((t:ℂ)-z)⁻¹ ∂mu) =
      (∫ _t : ℝ, (1:ℂ) ∂mu)+(∫ t : ℝ, 2*z*((t:ℂ)-z)⁻¹ ∂mu) := by
    simpa only [Pi.add_apply] using! integral_add (integrable_const (1:ℂ))
      ((integrable_inverse_real_sub_complex (mu:=mu) hz).const_mul (2*z))
  have h123 : (∫ t : ℝ, 1+2*z*((t:ℂ)-z)⁻¹+(1+z^2)*(((t:ℂ)-z)⁻¹)^2 ∂mu) =
      (∫ t : ℝ, 1+2*z*((t:ℂ)-z)⁻¹ ∂mu)+
        (∫ t : ℝ, (1+z^2)*(((t:ℂ)-z)⁻¹)^2 ∂mu) := by
    simpa only [Pi.add_apply] using! integral_add ((integrable_const (1:ℂ)).add
      ((integrable_inverse_real_sub_complex (mu:=mu) hz).const_mul (2*z)))
      ((integrable_inverse_real_sub_complex_sq (mu:=mu) hz).const_mul (1+z^2))
  rw [h123,h12,integral_const_mul,integral_const_mul]
  simp only [integral_const,smul_eq_mul,Complex.real_smul,mul_one,
    resolventTransform_apply,Complex.resolvent_real_eq_inv]

theorem poissonFinite_cauchy_square_integrable {nu : Measure ℝ} (hnu : IsPoissonFinite nu)
    {z : ℂ} (hz : z.im≠0) : Integrable (fun t : ℝ => (((t:ℂ)-z)⁻¹)^2) nu := by
  let rho := kreinWeightedMeasure nu
  letI : IsFiniteMeasure rho := isFiniteMeasure_kreinWeightedMeasure hnu
  have hrec : rho.withDensity (fun t => ENNReal.ofReal (1+t^2))=nu :=
    nu.withDensity_inv_one_add_sq_withDensity
  rw [← hrec,integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  convert (weighted_cauchy_square_integrable (mu:=rho) hz) using 1
  funext t
  simp only [ENNReal.toReal_ofReal (by positivity : 0≤1+t^2),Complex.real_smul,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow]

theorem poissonFinite_integral_cauchy_square {nu : Measure ℝ} (hnu : IsPoissonFinite nu)
    {z : ℂ} (hz : z.im≠0) :
    (∫ t, (((t:ℂ)-z)⁻¹)^2 ∂nu) =
      ((kreinWeightedMeasure nu).real univ:ℂ)+2*z*resolventTransform (kreinWeightedMeasure nu) z+
        (1+z^2)*(∫ t, (((t:ℂ)-z)⁻¹)^2 ∂(kreinWeightedMeasure nu)) := by
  let rho := kreinWeightedMeasure nu
  letI : IsFiniteMeasure rho := isFiniteMeasure_kreinWeightedMeasure hnu
  have hrec : rho.withDensity (fun t => ENNReal.ofReal (1+t^2))=nu :=
    nu.withDensity_inv_one_add_sq_withDensity
  conv_lhs => rw [← hrec,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun t : ℝ => (ENNReal.ofReal (1+t^2)).toReal • (((t:ℂ)-z)⁻¹)^2) =
      fun t : ℝ => (1+(t:ℂ)^2)*(((t:ℂ)-z)⁻¹)^2 := by
    funext t
    simp only [ENNReal.toReal_ofReal (by positivity : 0≤1+t^2),Complex.real_smul,
      Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow]
  rw [heq]
  exact integral_weighted_cauchy_square (mu:=rho) hz

theorem hasDerivAt_kreinLogarithm {nu : Measure ℝ} (hnu : IsPoissonFinite nu)
    {z : ℂ} (hz : z.im≠0) :
    HasDerivAt (kreinLogarithm nu) (∫ t, (((t:ℂ)-z)⁻¹)^2 ∂nu) z := by
  let rho := kreinWeightedMeasure nu
  letI : IsFiniteMeasure rho := isFiniteMeasure_kreinWeightedMeasure hnu
  have hres := hasDerivAt_resolventTransform_of_im_ne_zero (μ:=rho) hz
  have hd := ((hasDerivAt_id z).const_mul (rho.real univ:ℂ)).add
    ((((hasDerivAt_id z).pow 2).const_add 1).mul hres)
  have hd' : HasDerivAt
      (fun w : ℂ => (rho.real univ:ℂ)*w+(1+w^2)*resolventTransform rho w)
      ((rho.real univ:ℂ)+2*z*resolventTransform rho z+
        (1+z^2)*(∫ t, (((t:ℂ)-z)⁻¹)^2 ∂rho)) z := by
    simpa only [Nat.cast_ofNat,show 2-1=1 by decide,id_eq,Pi.pow_apply,Pi.mul_apply,
      Pi.add_apply,pow_one,mul_one,Complex.resolvent_real_eq_inv,add_assoc] using! hd
  have hevent : ∀ᶠ w : ℂ in 𝓝 z, w.im≠0 :=
    (isOpen_ne.preimage continuous_im).mem_nhds hz
  have heq : kreinLogarithm nu =ᶠ[𝓝 z]
      fun w : ℂ => (rho.real univ:ℂ)*w+(1+w^2)*resolventTransform rho w := by
    filter_upwards [hevent] with w hw
    exact (nu.integral_subtractedResolventKernel_eq_integral_nevanlinnaKernel hw).trans
      (rho.integral_nevanlinnaKernel_eq_add_mul_resolventTransform hw)
  rw [poissonFinite_integral_cauchy_square hnu hz]
  exact hd'.congr_of_eventuallyEq heq

#print axioms integrable_inverse_real_sub_complex_sq
#print axioms weighted_cauchy_square_identity
#print axioms weighted_cauchy_square_integrable
#print axioms integral_weighted_cauchy_square
#print axioms poissonFinite_cauchy_square_integrable
#print axioms poissonFinite_integral_cauchy_square
#print axioms hasDerivAt_kreinLogarithm

end Cantor.InverseSpectral
