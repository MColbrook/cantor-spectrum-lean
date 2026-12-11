module

public import Cantor.InverseSpectral.InfiniteAbel.DivisorExactMass
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # Exact L2 boundary mass from the literal density ratio

The weighted integral is converted using the actual measure identity.
The positive density is used only on the carrier; off the carrier both
density functions vanish almost everywhere. No integrability of the
quotient is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Set TauCeti
open scoped Topology ENNReal

theorem memLp_two_and_integral_norm_sq_of_density_ratio
    {K : Set ℝ} (hK : MeasurableSet K) {mu : Measure ℝ}
    {w v : ℝ→ℝ} {f : ℝ→ℂ} (hwM : Measurable w) (hw0 : ∀t,0≤w t)
    (hwK : ∀t∉K,w t=0)
    (hrepr : volume.withDensity (fun t=>ENNReal.ofReal (w t))=mu)
    (hvI : Integrable v volume) (hvK : ∀ᵐt∂volume,t∉K → v t=0)
    (hwpos : ∀ᵐt∂volume.restrict K,0<w t)
    (hfM : AEStronglyMeasurable f volume)
    (hf : ∀ᵐt∂volume.restrict K,‖f t‖^2=v t/w t) :
    MemLp f 2 mu ∧ (∫t,‖f t‖^2∂mu)=∫t,v t := by
  have heq : (fun t=>w t*‖f t‖^2)=ᵐ[volume] v := by
    filter_upwards [(ae_restrict_iff' hK).mp hf,(ae_restrict_iff' hK).mp hwpos,hvK]
      with t htf htw htv
    by_cases ht : t∈K
    · have he := (eq_div_iff (htw ht).ne').mp (htf ht)
      simpa only [mul_comm] using he
    · rw [hwK t ht,htv ht,zero_mul]
  have hi : Integrable (fun t=>‖f t‖^2) mu := by
    rw [←hrepr,TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
      hwM.aemeasurable (Eventually.of_forall hw0)]
    simpa only [smul_eq_mul] using hvI.congr heq.symm
  have hac : mu≪volume := by rw [←hrepr];exact withDensity_absolutelyContinuous _ _
  refine ⟨(memLp_two_iff_integrable_sq_norm (hfM.mono_ac hac)).mpr hi,?_⟩
  rw [←hrepr,TauCeti.MeasureTheory.integral_withDensity_ofReal
    hwM.aemeasurable (Eventually.of_forall hw0)]
  exact integral_congr_ae heq

#print axioms memLp_two_and_integral_norm_sq_of_density_ratio

end Cantor.InverseSpectral.InfiniteAbel
