module

public import Cantor.InverseSpectral.DirectCauchy.HomogeneousMeasurableExtension
public import Mathlib.Topology.TietzeExtension

/-! # Literal measurable zero extension of continuous carrier data

Tietze's actual continuous extension proves measurability of the zero
extension; the definition itself depends only on the carrier datum.
The genuine map integral theorem gives exact carrier/real-line
integrability and integral identities. This permits actual continuous
carrier tests in the real-measure local ratio and covering estimates.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Set

def zeroExtendCarrierData {K : Set ℝ} (f : C(K,ℝ)) (t : ℝ) : ℝ := by
  classical
  exact if ht : t∈K then f ⟨t,ht⟩ else 0

theorem measurable_zeroExtendCarrierData {K : Set ℝ} (hK : IsClosed K) (f : C(K,ℝ)) :
    Measurable (zeroExtendCarrierData f) := by
  obtain ⟨v,hv⟩ := ContinuousMap.exists_restrict_eq hK f
  have heq : zeroExtendCarrierData f=K.indicator v := by
    funext t
    by_cases ht : t∈K
    · have hmatch := congrArg (fun g : C(K,ℝ) => g ⟨t,ht⟩) hv
      simpa only [zeroExtendCarrierData,dif_pos ht,indicator_of_mem ht] using! hmatch.symm
    · simp only [zeroExtendCarrierData,dif_neg ht,indicator_of_notMem ht]
  rw [heq]
  exact v.continuous.measurable.indicator hK.measurableSet

theorem integrable_zeroExtendCarrierData_map {K : Set ℝ} [CompactSpace K]
    (hK : IsClosed K) (nu : Measure K) [IsFiniteMeasure nu] (f : C(K,ℝ)) :
    Integrable (zeroExtendCarrierData f) (nu.map Subtype.val) := by
  apply (integrable_map_measure (measurable_zeroExtendCarrierData hK f).aestronglyMeasurable
    measurable_subtypeVal.aemeasurable).2
  have hfi : Integrable f nu := by
    simpa using! f.continuous.continuousOn.integrableOn_compact (μ:=nu) isCompact_univ
  apply hfi.congr
  exact Eventually.of_forall (fun x => by simp only [Function.comp_def,zeroExtendCarrierData,dif_pos x.property])

theorem integral_zeroExtendCarrierData_map {K : Set ℝ}
    (hK : IsClosed K) (nu : Measure K) (f : C(K,ℝ)) :
    (∫t,zeroExtendCarrierData f t∂nu.map Subtype.val)=∫x,f x∂nu := by
  rw [integral_map measurable_subtypeVal.aemeasurable
    (measurable_zeroExtendCarrierData hK f).aestronglyMeasurable]
  congr 1
  funext x
  simp only [zeroExtendCarrierData,dif_pos x.property]

theorem zeroExtendCarrierData_nonneg {K : Set ℝ} {f : C(K,ℝ)} (hf : 0≤f) :
    ∀t,0≤zeroExtendCarrierData f t := by
  intro t
  by_cases ht : t∈K
  · simpa only [zeroExtendCarrierData,dif_pos ht] using! hf ⟨t,ht⟩
  · simp only [zeroExtendCarrierData,dif_neg ht,le_refl]

#print axioms measurable_zeroExtendCarrierData
#print axioms integrable_zeroExtendCarrierData_map
#print axioms integral_zeroExtendCarrierData_map
#print axioms zeroExtendCarrierData_nonneg

end Cantor.InverseSpectral.DirectCauchy
