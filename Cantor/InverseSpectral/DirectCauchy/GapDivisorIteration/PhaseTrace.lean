module

public import Cantor.InverseSpectral.DirectCauchy.GapDivisorIteration.PhaseFatou

/-! # A genuine finite product trace inherits the reflectionless direction

No nonzero limiting divisor density is assumed. The actual finite
complex product trace and the nonzero base trace give a finite ratio
limit; the proved unit phase forces that ratio to be nonnegative real.
The resulting product trace may be zero.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter
open scoped Topology

theorem pure_imaginary_trace_of_positive_product_phase {X : Type*}
    {l : Filter X} [l.NeBot] {R F G : X→ℂ} {a : ℝ} {g : ℂ}
    (ha : 0<a) (hF : Tendsto F l (𝓝 ((a:ℂ)*I)))
    (hG : Tendsto G l (𝓝 g))
    (hprod : ∀ᶠz in l,G z=R z*F z)
    (hphase : Tendsto (fun z => R z/(‖R z‖:ℂ)) l (𝓝 1)) :
    g.re=0 ∧ 0≤g.im := by
  have haI : (a:ℂ)*I≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') I_ne_zero
  have hFne : ∀ᶠz in l,F z≠0 := hF.eventually_ne haI
  let ell : ℂ := g/((a:ℂ)*I)
  have hR : Tendsto R l (𝓝 ell) := by
    apply (hG.div hF haI).congr'
    filter_upwards [hprod,hFne] with z hz hne
    change G z/F z=R z
    rw [hz,mul_div_cancel_right₀ _ hne]
  have hnorm := Complex.continuous_ofReal.continuousAt.tendsto.comp hR.norm
  have hweighted := hnorm.mul hphase
  have hcancel (z : X) : (‖R z‖:ℂ)*(R z/(‖R z‖:ℂ))=R z := by
    by_cases hz : R z=0
    · simp [hz]
    · have hnormne : (‖R z‖:ℂ)≠0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      field_simp [hnormne]
  have hreal : ell=(‖ell‖:ℂ) := by
    have heq := tendsto_nhds_unique hR (hweighted.congr' (Eventually.of_forall hcancel))
    simpa only [mul_one] using heq
  have hg : g=ell*((a:ℂ)*I) := by
    have hsame : (fun z => R z*F z)=ᶠ[l]G := by
      filter_upwards [hprod] with z hz
      exact hz.symm
    exact tendsto_nhds_unique hG ((hR.mul hF).congr' hsame)
  rw [hreal] at hg
  rw [hg]
  constructor
  · simp
  · simpa only [mul_im,mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,mul_one,
      zero_mul,zero_add,add_zero] using mul_nonneg (norm_nonneg ell) ha.le

#print axioms pure_imaginary_trace_of_positive_product_phase

end Cantor.InverseSpectral.DirectCauchy
