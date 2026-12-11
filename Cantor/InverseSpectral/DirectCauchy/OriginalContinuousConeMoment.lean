module

public import Cantor.InverseSpectral.DirectCauchy.OriginalConeMaximal
public import Cantor.InverseSpectral.DirectCauchy.CarrierMaximalMoment

/-! # Genuine Lp cone estimates for actual continuous Dirichlet data

The original-only cone comparison and canonical strong
Hardy--Littlewood theorem yield a literal cone-moment bound. The input
is the actual ambient Lebesgue Lp seminorm of the zero extension.
The constants are uniform over all nonnegative continuous carrier data.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti UpperHalfPlane
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal

theorem nonnegative_lintegral_rpow_eq_eLpNorm_rpow {g : ℝ→ℝ}
    (hgm : AEStronglyMeasurable g volume) (hg0 : ∀t,0≤g t) {P : ℝ} (hP : 0<P) :
    (∫⁻t,ENNReal.ofReal (g t)^P)=eLpNorm g (ENNReal.ofReal P) volume^P := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hP).ne'
    ENNReal.ofReal_ne_top hgm,ENNReal.toReal_ofReal hP.le,←ENNReal.rpow_mul]
  have hprod : (1/P)*P=1 := by field_simp
  rw [hprod,ENNReal.rpow_one]
  apply lintegral_congr
  intro t
  rw [Real.eNorm_eq_ofReal (hg0 t)]

theorem actual_original_continuous_cone_moment_bound {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (nu : Measure (compactSpectrum E)) (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    (mu : ℂ→Measure (compactSpectrum E))
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p)) :
    ∃q C : ℝ,1<q ∧ 0≤C ∧ ∀P : ℝ,q<P →
      ∀f : C(compactSpectrum E,ℝ),(∀x,0≤f x) →
        (∫⁻c in compactSpectrum E,coneMaximal (boundaryHarmonicIntegral mu f) c^P)≤
          (ENNReal.ofReal C^P*maximalFunctionConst 1 (P/q))*
            eLpNorm (zeroExtendCarrierData f) (ENNReal.ofReal P) volume^P := by
  obtain ⟨q,C,hq,hC,hcone⟩ :=
    actual_original_cone_integral_le_ordinary_maximal hE hmin hU hk hden nu hnu mu hmu
  refine ⟨q,C,hq,hC,?_⟩
  intro P hP f hf
  have hP0 : 0<P := (zero_lt_one.trans hq).trans hP
  have hCpow : ENNReal.ofReal C^P≠⊤ := ENNReal.rpow_ne_top_of_nonneg hP0.le ENNReal.ofReal_ne_top
  have hbound := carrierPowerMaximal_moment_le (isCompact_compactSpectrum hE hmin) f
    (zero_lt_one.trans hq) hP
  rw [nonnegative_lintegral_rpow_eq_eLpNorm_rpow
    (measurable_zeroExtendCarrierData (isClosed_compactSpectrum hE hmin) f).aestronglyMeasurable
    (zeroExtendCarrierData_nonneg hf) hP0] at hbound
  calc
    (∫⁻c in compactSpectrum E,coneMaximal (boundaryHarmonicIntegral mu f) c^P)≤
        ∫⁻c in compactSpectrum E,(ENNReal.ofReal C*ENNReal.ofReal (carrierPowerMaximal f q c))^P := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (isClosed_compactSpectrum hE hmin).measurableSet] with c hc
      exact ENNReal.rpow_le_rpow (hcone f hf c hc) hP0.le
    _=ENNReal.ofReal C^P*(∫⁻c in compactSpectrum E,ENNReal.ofReal (carrierPowerMaximal f q c)^P) := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hP0.le]
      exact lintegral_const_mul' _ _ hCpow
    _≤ENNReal.ofReal C^P*(maximalFunctionConst 1 (P/q)*
        eLpNorm (zeroExtendCarrierData f) (ENNReal.ofReal P) volume^P) :=
      mul_le_mul le_rfl hbound zero_le zero_le
    _=(ENNReal.ofReal C^P*maximalFunctionConst 1 (P/q))*
        eLpNorm (zeroExtendCarrierData f) (ENNReal.ofReal P) volume^P := by rw [mul_assoc]

#print axioms nonnegative_lintegral_rpow_eq_eLpNorm_rpow
#print axioms actual_original_continuous_cone_moment_bound

end Cantor.InverseSpectral.DirectCauchy
