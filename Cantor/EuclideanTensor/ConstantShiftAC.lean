module

public import Cantor.EuclideanTensor.ConstantShift

/-! Actual PVM translation and pure absolutely continuous spectrum under a
constant potential shift, in every finite Euclidean dimension. -/

@[expose] public noncomputable section

namespace Cantor.EuclideanTensor

open Cantor.Operators TauCeti MeasureTheory
open scoped BoundedContinuousFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem spectralIntegral_constant (P : ProjValMeasure ℝ H) (c : ℂ) :
    P.spectralIntegral (fun _ : ℝ=>c) measurable_const=
      (c • ContinuousLinearMap.id ℂ H).toPMap ⊤ := by
  have h := P.spectralIntegral_coe_boundedBorelFunction (c • (1 : BoundedBorelFunction ℝ))
  have hfun : (c • (1 : ℝ→ℂ))=(fun _=>c) := by ext x; simp
  simpa only [FunLike.coe_smul,FunLike.coe_one,hfun,Pi.smul_apply,
    Pi.one_apply,smul_eq_mul,mul_one,map_smul,map_one,ContinuousLinearMap.one_def] using! h

set_option backward.isDefEq.respectTransparency false in
theorem subScalar_eq_sub_constantMap (A : H→ₗ.[ℂ]H) (c : ℂ) :
    A.subScalar c=A-(c • ContinuousLinearMap.id ℂ H).toPMap ⊤ := by
  apply LinearPMap.ext
  · simp only [LinearPMap.subScalar_domain,LinearPMap.sub_domain,
      LinearMap.toPMap_domain,inf_top_eq]
  · intro x hx hy
    rw [LinearPMap.subScalar_apply,LinearPMap.sub_apply]
    rfl

theorem measure_map_sub_constant_ac {mu : Measure ℝ} (hmu : mu ≪ volume) (c : ℝ) :
    Measure.map (fun x : ℝ=>x-c) mu ≪ volume := by
  have hq : QuasiMeasurePreserving (fun x : ℝ=>x-c) (volume:Measure ℝ) volume := by
    simpa only [sub_eq_add_neg] using (measurePreserving_add_right volume (-c)).quasiMeasurePreserving
  have hf : Measurable (fun x : ℝ=>x-c) := measurable_id.sub measurable_const
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [Measure.map_apply hf hs]
  apply hmu
  have hzero := hq.absolutelyContinuous hz
  rwa [Measure.map_apply hf hs] at hzero

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem spectralPVM_sub_constant (V : E→ᵇℝ) (c : ℝ) :
    (schrodinger (V-BoundedContinuousFunction.const E c)).spectralPVM
      (schrodinger_isSelfAdjoint E (V-BoundedContinuousFunction.const E c))=
    ((schrodinger V).spectralPVM (schrodinger_isSelfAdjoint E V)).map
      (fun t : ℝ=>t-c) (measurable_id.sub measurable_const) := by
  let A := schrodinger V
  let hA := schrodinger_isSelfAdjoint E V
  let P := A.spectralPVM hA
  have hf : Measurable (fun t : ℝ=>t-c) := measurable_id.sub measurable_const
  have hle := P.sub_le_spectralIntegral_sub Complex.continuous_ofReal.measurable
    (measurable_const : Measurable (fun _ : ℝ=>(c:ℂ)))
  have hfun : (Complex.ofReal-(fun _ : ℝ=>(c:ℂ)))=(fun t : ℝ=>((t-c:ℝ):ℂ)) := by
    ext t
    simp only [Pi.sub_apply,Complex.ofReal_sub]
  simp only [hfun] at hle
  have hle' : schrodinger (V-BoundedContinuousFunction.const E c) ≤
      P.spectralIntegral (fun t : ℝ=>((t-c:ℝ):ℂ))
        (Complex.continuous_ofReal.measurable.comp hf) := by
    simpa only [P,A,hA,(schrodinger_isSelfAdjoint E V).spectralIntegral_ofReal_spectralPVM,
      spectralIntegral_constant,←subScalar_eq_sub_constantMap,
      ←schrodinger_sub_constant_eq_subScalar,Pi.sub_apply,←Complex.ofReal_sub] using! hle
  have heq : P.spectralIntegral (fun t : ℝ=>((t-c:ℝ):ℂ))
      (Complex.continuous_ofReal.measurable.comp hf)=schrodinger (V-BoundedContinuousFunction.const E c) :=
    (LinearPMap.eq_of_le_of_isSelfAdjoint
      (schrodinger_isSelfAdjoint E (V-BoundedContinuousFunction.const E c))
      (P.isSelfAdjoint_spectralIntegral_ofReal hf) hle').symm
  exact (schrodinger_isSelfAdjoint E (V-BoundedContinuousFunction.const E c)).spectralPVM_eq_map_of_spectralIntegral_ofReal_eq P hf heq

theorem schrodingerPureAC_sub_constant (V : E→ᵇℝ) (c : ℝ) (hV : SchrodingerPureAC V) :
    SchrodingerPureAC (V-BoundedContinuousFunction.const E c) := by
  intro x
  rw [spectralPVM_sub_constant,TauCeti.ProjValMeasure.map_diag]
  exact measure_map_sub_constant_ac (hV x) c

#print axioms spectralIntegral_constant
#print axioms spectralPVM_sub_constant
#print axioms schrodingerPureAC_sub_constant

end Cantor.EuclideanTensor
