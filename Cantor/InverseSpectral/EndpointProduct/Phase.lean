module

public import Cantor.InverseSpectral.EndpointProduct.Primitive
public import Cantor.InverseSpectral.Realization.PhaseBoundary
public import Cantor.InverseSpectral.Realization.EndpointSector
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Exact countable endpoint phase decomposition

The endpoint phase on the remaining half-line is one half there and zero
on every gap. Disjoint Bochner integration gives its logarithm as the
half-line logarithm minus the actual countable sum of gap integrals.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.EndpointProduct

open Complex MeasureTheory Set TauCeti Filter Topology
open Cantor.InverseSpectral.Realization
open scoped BigOperators NNReal

variable {ι : Type*} [Countable ι]

def endpointSet (a b : ι→ℝ) : Set ℝ := Ici 0 \ ⋃ j,Ioo (a j) (b j)

def endpointPhase (a b : ι→ℝ) : ℝ→ℝ≥0 := dirichletPhase (endpointSet a b) a a

theorem measurableSet_endpointSet (a b : ι→ℝ) : MeasurableSet (endpointSet a b) :=
  measurableSet_Ici.diff (MeasurableSet.iUnion (fun _=>measurableSet_Ioo))

theorem measurable_endpointPhase (a b : ι→ℝ) : Measurable (endpointPhase a b) :=
  measurable_dirichletPhase (measurableSet_endpointSet a b) a a

theorem endpoint_log_eq_setIntegral (a b : ι→ℝ) (z : ℂ) :
    kreinLogarithm (phaseMeasure (endpointPhase a b)) z=
      (1/2:ℂ)*(∫ t in endpointSet a b,subtractedResolventKernel z t) := by
  classical
  rw [kreinLogarithm_phaseMeasure_eq_integral (measurable_endpointPhase a b)]
  have hfun : (fun t : ℝ=>subtractedResolventKernel z t*(endpointPhase a b t:ℝ))=
      (endpointSet a b).indicator (fun t=>(1/2:ℂ)*subtractedResolventKernel z t) := by
    funext t
    change subtractedResolventKernel z t*(dirichletPhase (endpointSet a b) a a t:ℝ)=_
    rw [endpointPhase_eq]
    by_cases ht : t∈endpointSet a b
    · simp [ht,mul_comm]
    · simp [ht]
  rw [hfun,integral_indicator (measurableSet_endpointSet a b),integral_const_mul]

theorem endpoint_log_eq_gap_sum (a b : ι→ℝ) (ha : ∀j,0≤a j)
    (hdisj : Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    {z : ℂ} (hz : 0<z.im) :
    kreinLogarithm (phaseMeasure (endpointPhase a b)) z=
      (1/2:ℂ)*(halfLineKreinLog z-∑'j,intervalKreinLog (a j) (b j) z) := by
  have hsubset : (⋃j,Ioo (a j) (b j))⊆Ici 0 := by
    intro t ht
    obtain ⟨j,hj⟩ := mem_iUnion.mp ht
    exact (ha j).trans hj.1.le
  have hpf : IsPoissonFinite (volume.restrict (Ici (0:ℝ))) :=
    poissonFinite_of_le_volume Measure.restrict_le_self
  have hi : IntegrableOn (subtractedResolventKernel z) (Ici (0:ℝ)) :=
    integrable_subtractedResolventKernel ((isPoissonFinite_iff_lintegral_lt_top _).mp hpf) hz.ne'
  rw [endpoint_log_eq_setIntegral,endpointSet,
    setIntegral_sdiff (MeasurableSet.iUnion fun _=>measurableSet_Ioo) hi hsubset,
    integral_iUnion (fun _=>measurableSet_Ioo) hdisj (hi.mono_set hsubset),
    integral_Ici_eq_integral_Ioi]
  rfl

theorem endpoint_log_eq_finite_gap_sum [Fintype ι] (a b : ι→ℝ) (ha : ∀j,0≤a j)
    (hdisj : Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    {z : ℂ} (hz : 0<z.im) :
    kreinLogarithm (phaseMeasure (endpointPhase a b)) z=
      (1/2:ℂ)*(halfLineKreinLog z-∑j,intervalKreinLog (a j) (b j) z) := by
  simpa only [tsum_fintype] using endpoint_log_eq_gap_sum a b ha hdisj hz

#print axioms endpoint_log_eq_setIntegral
#print axioms endpoint_log_eq_gap_sum
#print axioms endpoint_log_eq_finite_gap_sum

end Cantor.InverseSpectral.EndpointProduct
