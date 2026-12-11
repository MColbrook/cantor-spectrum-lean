module

public import Cantor.InverseSpectral.IntervalCauchy
public import TauCeti.Analysis.Complex.Pick.Herglotz.Basic
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import TauCeti.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Differentiating the actual finite-interval Krein integral

The genuine finite-measure resolvent derivative from Mathlib/Tau Ceti is
combined with the exact interval FTC. The subtraction term is proved
integrable and constant in the complex parameter.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral

open Complex MeasureTheory Set TauCeti Filter Topology

def intervalKreinLog (a b : ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioo a b, subtractedResolventKernel z t

theorem continuous_kreinSubtraction :
    Continuous (fun t : ℝ => (t:ℂ)/(1+(t:ℂ)^2)) :=
  Complex.continuous_ofReal.div
    (continuous_const.add (Complex.continuous_ofReal.pow 2))
    (fun t => Complex.one_add_ofReal_sq_ne_zero t)

theorem intervalKreinLog_eq_sub_resolvent (a b : ℝ) {z : ℂ} (hz : z.im≠0) :
    intervalKreinLog a b z =
      resolventTransform (volume.restrict (Ioo a b)) z -
        ∫ t in Ioo a b, (t:ℂ)/(1+(t:ℂ)^2) := by
  letI : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hr : IntegrableOn (fun t : ℝ => ((t:ℂ)-z)⁻¹) (Ioo a b) := by
    change Integrable (fun t : ℝ => ((t:ℂ)-z)⁻¹) (volume.restrict (Ioo a b))
    convert (integrable_resolvent_of_im_ne_zero (μ:=volume.restrict (Ioo a b)) hz) using 1
    funext t
    simp only [Complex.resolvent_real_eq_inv]
  have hs : IntegrableOn (fun t : ℝ => (t:ℂ)/(1+(t:ℂ)^2)) (Ioo a b) :=
    (continuous_kreinSubtraction.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  simp only [intervalKreinLog,subtractedResolventKernel_def,
    integral_sub hr hs,resolventTransform_apply,Complex.resolvent_real_eq_inv]

theorem hasDerivAt_intervalKreinLog {a b : ℝ} (hab : a≤b) {z : ℂ} (hz : z.im≠0) :
    HasDerivAt (intervalKreinLog a b)
      (((a:ℂ)-z)⁻¹-((b:ℂ)-z)⁻¹) z := by
  letI : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hres : HasDerivAt (resolventTransform (volume.restrict (Ioo a b)))
      (((a:ℂ)-z)⁻¹-((b:ℂ)-z)⁻¹) z := by
    have hd := hasDerivAt_resolventTransform_of_im_ne_zero
      (μ:=volume.restrict (Ioo a b)) hz
    simp only [Complex.resolvent_real_eq_inv,
      setIntegral_inverse_real_sub_complex_sq hz hab] at hd
    exact hd
  have hevent : ∀ᶠ w : ℂ in 𝓝 z, w.im≠0 :=
    (isOpen_ne.preimage continuous_im).mem_nhds hz
  have heq : intervalKreinLog a b =ᶠ[𝓝 z]
      fun w => resolventTransform (volume.restrict (Ioo a b)) w -
        ∫ t in Ioo a b, (t:ℂ)/(1+(t:ℂ)^2) := by
    filter_upwards [hevent] with w hw
    exact intervalKreinLog_eq_sub_resolvent a b hw
  exact (hres.sub_const _).congr_of_eventuallyEq heq

#print axioms continuous_kreinSubtraction
#print axioms intervalKreinLog_eq_sub_resolvent
#print axioms hasDerivAt_intervalKreinLog

end Cantor.InverseSpectral
