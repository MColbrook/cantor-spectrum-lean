module

public import Cantor.InverseSpectral.DirectCauchy.HomogeneousMeasurableExtension
public import Mathlib.Basic.Real.ConjExponents

/-! # Genuine small-power square integrability under an Lp density

An actual L1 trace and an actual density in Lp, p>1, give a strictly
positive power of that trace in actual L2 of the weighted measure.
The exponent is constructed from the conjugate exponent, and the proof
is the canonical Holder inequality together with the actual change of
measure theorem. No weighted integrability premise is added.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Set
open scoped ENNReal

theorem integrable_small_power_withDensity {X : Type*} [MeasurableSpace X]
    {nu : Measure X} {w : X→ℝ} (hwm : Measurable w) (hw0 : ∀x,0≤w x)
    {p : ℝ} (hp : 1<p) (hw : MemLp w (ENNReal.ofReal p) nu)
    {f : X→ℂ} (hf : Integrable f nu) :
    Integrable (fun x => ‖f x‖^((Real.conjExponent p)⁻¹))
      (nu.withDensity (fun x => ENNReal.ofReal (w x))) := by
  let q : ℝ := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq0 : 0<q := hpq.symm.pos
  letI : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 := hpq.ennrealOfReal
  have hfrac : (1:ℝ≥0∞)/(ENNReal.ofReal q⁻¹)=ENNReal.ofReal q := by
    rw [one_div,ENNReal.ofReal_inv_of_pos hq0,inv_inv]
  have hfp : MemLp (fun x => ‖f x‖^q⁻¹) (ENNReal.ofReal q) nu := by
    simpa only [ENNReal.toReal_ofReal (inv_nonneg.mpr hq0.le),hfrac] using!
      (memLp_one_iff_integrable.mpr hf).norm_rpow_div (ENNReal.ofReal q⁻¹)
  have hproduct : Integrable (fun x => w x*‖f x‖^q⁻¹) nu := hw.integrable_mul hfp
  apply (integrable_withDensity_iff_integrable_smul' hwm.ennreal_ofReal
    (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))).2
  simpa only [ENNReal.toReal_ofReal (hw0 _),smul_eq_mul] using! hproduct

theorem exists_small_power_memLp_two_withDensity {X : Type*} [MeasurableSpace X]
    {nu : Measure X} {w : X→ℝ} (hwm : Measurable w) (hw0 : ∀x,0≤w x)
    {p : ℝ} (hp : 1<p) (hw : MemLp w (ENNReal.ofReal p) nu) :
    ∃beta : ℝ,0<beta ∧ ∀f : X→ℂ,Integrable f nu →
      MemLp (fun x => ‖f x‖^beta) 2 (nu.withDensity (fun x => ENNReal.ofReal (w x))) := by
  let q : ℝ := Real.conjExponent p
  have hq0 : 0<q := (Real.HolderConjugate.conjExponent hp).symm.pos
  let beta : ℝ := q⁻¹/2
  have hbeta : 0<beta := div_pos (inv_pos.mpr hq0) (by norm_num)
  refine ⟨beta,hbeta,?_⟩
  intro f hf
  have hint := integrable_small_power_withDensity hwm hw0 hp hw hf
  have hmeas : AEStronglyMeasurable (fun x => ‖f x‖^beta)
      (nu.withDensity (fun x => ENNReal.ofReal (w x))) :=
    ((hf.aestronglyMeasurable.norm.aemeasurable.pow_const beta).aestronglyMeasurable).mono_ac
      (withDensity_absolutelyContinuous _ _)
  apply (integrable_norm_rpow_iff hmeas (by norm_num : (2:ℝ≥0∞)≠0)
    (by norm_num : (2:ℝ≥0∞)≠∞)).mp
  convert! hint using 1
  ext x
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  simp only [ENNReal.toReal_ofNat]
  rw [←Real.rpow_mul (norm_nonneg _)]
  congr 1
  dsimp only [beta,q]
  ring

#print axioms integrable_small_power_withDensity
#print axioms exists_small_power_memLp_two_withDensity

end Cantor.InverseSpectral.DirectCauchy
