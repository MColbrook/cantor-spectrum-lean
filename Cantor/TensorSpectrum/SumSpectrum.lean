module

public import Cantor.TensorSpectrum.SpectralSupport
public import TauCeti.MeasureTheory.Group.Convolution.MeasureSupport
public import Cantor.SpectralAssembly.SetSum
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Bottom

/-! # The spectrum of the constructed tensor Stone generator -/

public section

namespace Cantor.TensorSpectrum

open Set MeasureTheory TauCeti TauCeti.Semigroups UniformSpace TensorProduct
open scoped Pointwise Topology TensorProduct ENNReal InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem tensorGenerator_diag_eq_conv (U : StronglyContinuousGroup E)
    (V : StronglyContinuousGroup F) (hU : U.IsUnitary) (hV : V.IsUnitary) (x : E) (y : F) :
    ((tensorGenerator U V hU hV).spectralPVM (isSelfAdjoint_tensorGenerator U V hU hV)).diag
        ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F)) =
      (stonePVM U hU).diag x ∗ (stonePVM V hV).diag y := by
  simpa only [tensorGenerator,stonePVM] using tensor_stone_diag_eq_conv U V hU hV x y

theorem tensorGenerator_spectrum_subset (U : StronglyContinuousGroup E)
    (V : StronglyContinuousGroup F) (hU : U.IsUnitary) (hV : V.IsUnitary) :
    (tensorGenerator U V hU hV).realSpectrum ⊆
      closure ((U.stoneGenerator hU).realSpectrum + (V.stoneGenerator hV).realSpectrum) := by
  let A := tensorGenerator U V hU hV
  let hA := isSelfAdjoint_tensorGenerator U V hU hV
  let P := A.spectralPVM hA
  let C := closure ((U.stoneGenerator hU).realSpectrum + (V.stoneGenerator hV).realSpectrum)
  have hC : IsClosed C := isClosed_closure
  have hpure (x : E) (y : F) :
      P.diag ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F)) Cᶜ = 0 := by
    rw [show P.diag ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F)) =
      (stonePVM U hU).diag x ∗ (stonePVM V hV).diag y from
        tensorGenerator_diag_eq_conv U V hU hV x y]
    exact Measure.ae_mem_conv_of_ae_mem hC.measurableSet
      (fun _ hs => subset_closure hs)
      (diag_ae_mem_realSpectrum (U.isSelfAdjoint_stoneGenerator hU) x)
      (diag_ae_mem_realSpectrum (V.isSelfAdjoint_stoneGenerator hV) y)
  have hproj : P.proj Cᶜ hC.isOpen_compl.measurableSet = 0 := by
    apply TensorProduct.completion_ext
    intro x y
    simpa only [zero_apply] using
      (P.diag_apply_eq_zero_iff hC.isOpen_compl.measurableSet _).mp (hpure x y)
  apply realSpectrum_subset_of_diag_conull hA hC
  intro z
  exact (P.proj_eq_zero_iff_forall_diag_apply_eq_zero Cᶜ hC.isOpen_compl.measurableSet).mp hproj z

/-- Product mass in two intervals supplies positive convolution mass in the
interval of their sums. This is an exact measure calculation. -/
theorem conv_interval_pos {mu nu : Measure ℝ} [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    {a b r : ℝ} (_hr : 0<r)
    (ha : 0 < mu (Ioo (a-r/2) (a+r/2))) (hb : 0 < nu (Ioo (b-r/2) (b+r/2))) :
    0 < (mu ∗ nu) (Ioo (a+b-r) (a+b+r)) := by
  rw [Measure.conv,Measure.map_apply measurable_add measurableSet_Ioo]
  have hpos : 0 < (mu.prod nu) (Ioo (a-r/2) (a+r/2) ×ˢ Ioo (b-r/2) (b+r/2)) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos ha.ne' hb.ne'
  apply hpos.trans_le (measure_mono _)
  intro p hp
  exact ⟨by linarith [hp.1.1,hp.2.1],by linarith [hp.1.2,hp.2.2]⟩

theorem sum_subset_tensorGenerator_spectrum (U : StronglyContinuousGroup E)
    (V : StronglyContinuousGroup F) (hU : U.IsUnitary) (hV : V.IsUnitary) :
    (U.stoneGenerator hU).realSpectrum + (V.stoneGenerator hV).realSpectrum ⊆
      (tensorGenerator U V hU hV).realSpectrum := by
  rintro _ ⟨a,ha,b,hb,rfl⟩
  apply (mem_realSpectrum_iff_diag_intervals (isSelfAdjoint_tensorGenerator U V hU hV) _).mpr
  intro r hr
  obtain ⟨x,hx⟩ := (mem_realSpectrum_iff_diag_intervals
    (U.isSelfAdjoint_stoneGenerator hU) a).mp ha (r/2) (by linarith)
  obtain ⟨y,hy⟩ := (mem_realSpectrum_iff_diag_intervals
    (V.isSelfAdjoint_stoneGenerator hV) b).mp hb (r/2) (by linarith)
  refine ⟨((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : Completion (E ⊗[ℂ] F)),?_⟩
  rw [tensorGenerator_diag_eq_conv]
  exact conv_interval_pos hr hx hy

/-- Exact spectrum of the actual tensor generator, before using
semiboundedness to remove the closure of the Minkowski sum. -/
theorem realSpectrum_tensorGenerator (U : StronglyContinuousGroup E)
    (V : StronglyContinuousGroup F) (hU : U.IsUnitary) (hV : V.IsUnitary) :
    (tensorGenerator U V hU hV).realSpectrum =
      closure ((U.stoneGenerator hU).realSpectrum + (V.stoneGenerator hV).realSpectrum) := by
  apply Subset.antisymm (tensorGenerator_spectrum_subset U V hU hV)
  exact closure_minimal (sum_subset_tensorGenerator_spectrum U V hU hV)
    (isClosed_realSpectrum (isSelfAdjoint_tensorGenerator U V hU hV))

#print axioms realSpectrum_tensorGenerator
#print axioms tensorGenerator_diag_eq_conv

/-- Under the ordinary lower quadratic-form bounds, the closure in the tensor
spectrum formula disappears. The conclusion is the actual Minkowski sum. -/
theorem realSpectrum_tensorGenerator_of_semibounded (U : StronglyContinuousGroup E)
    (V : StronglyContinuousGroup F) (hU : U.IsUnitary) (hV : V.IsUnitary)
    {alpha beta : ℝ}
    (hUlow : ∀ x : (U.stoneGenerator hU).domain,
      alpha*‖(x:E)‖^2 ≤ Complex.re ⟪U.stoneGenerator hU x,(x:E)⟫_ℂ)
    (hVlow : ∀ y : (V.stoneGenerator hV).domain,
      beta*‖(y:F)‖^2 ≤ Complex.re ⟪V.stoneGenerator hV y,(y:F)⟫_ℂ) :
    (tensorGenerator U V hU hV).realSpectrum =
      (U.stoneGenerator hU).realSpectrum + (V.stoneGenerator hV).realSpectrum := by
  rw [realSpectrum_tensorGenerator]
  apply IsClosed.closure_eq
  exact Cantor.SpectralAssembly.isClosed_add_of_bddBelow
    (isClosed_realSpectrum (U.isSelfAdjoint_stoneGenerator hU))
    (isClosed_realSpectrum (V.isSelfAdjoint_stoneGenerator hV))
    ⟨alpha,(U.isSelfAdjoint_stoneGenerator hU).realSpectrum_subset_Ici hUlow⟩
    ⟨beta,(V.isSelfAdjoint_stoneGenerator hV).realSpectrum_subset_Ici hVlow⟩

#print axioms realSpectrum_tensorGenerator_of_semibounded

end Cantor.TensorSpectrum
