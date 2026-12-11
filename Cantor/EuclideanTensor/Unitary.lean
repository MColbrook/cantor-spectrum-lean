module

public import Cantor.Operators.Domain
public import TauCeti.Analysis.InnerProductSpace.L2.TensorProduct
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The genuine Euclidean L² tensor-product unitary

Canonical Fubini/Hilbert-basis tensor-product proofs and the actual
volume-preserving Euclidean product identification supply this unitary.
It is not a unitary or intertwining hypothesis. Its pure tensors are the
actual products of the L² representatives almost everywhere.

Reuse: Tau Ceti contributors, Apache-2.0, canonical commit
2d98ec7a2fe297d5f4efbc5a0425d49d53383ce0; Mathlib's Euclidean Haar-volume
identification at commit 9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52.
-/

@[expose] public noncomputable section

namespace Cantor.EuclideanTensor

open MeasureTheory UniformSpace Cantor.Operators
open scoped TensorProduct

variable (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

abbrev EuclideanProd := WithLp 2 (E×F)

theorem volumePreserving_ofLp :
    MeasurePreserving (@WithLp.ofLp 2 (E×F))
      (volume : Measure (EuclideanProd E F)) ((volume : Measure E).prod (volume : Measure F)) := by
  rw [← Measure.volume_eq_prod]
  exact WithLp.volume_preserving_ofLp E F

theorem volumePreserving_toLp :
    MeasurePreserving (@WithLp.toLp 2 (E×F))
      ((volume : Measure E).prod (volume : Measure F)) (volume : Measure (EuclideanProd E F)) := by
  rw [← Measure.volume_eq_prod]
  exact WithLp.volume_preserving_toLp E F

def productL2Equiv :
    Lp ℂ 2 ((volume : Measure E).prod (volume : Measure F)) ≃ₗᵢ[ℂ]
      L2Space (EuclideanProd E F) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (volumePreserving_ofLp E F) (volumePreserving_toLp E F)
    (Filter.Eventually.of_forall fun _ => rfl)

def l2TensorUnitary : Completion (L2Space E ⊗[ℂ] L2Space F) ≃ₗᵢ[ℂ]
    L2Space (EuclideanProd E F) :=
  (Lp.completedTensorProdEquiv (𝕜 := ℂ) (μ := volume) (ν := volume)).trans (productL2Equiv E F)

def l2Product (f : L2Space E) (g : L2Space F) : L2Space (EuclideanProd E F) :=
  productL2Equiv E F (Lp.prodMul f g)

theorem l2TensorUnitary_tmul (f : L2Space E) (g : L2Space F) :
    l2TensorUnitary E F ((f ⊗ₜ[ℂ] g : L2Space E ⊗[ℂ] L2Space F) :
      Completion (L2Space E ⊗[ℂ] L2Space F))=l2Product E F f g := by
  simp only [l2TensorUnitary,LinearIsometryEquiv.trans_apply,Lp.completedTensorProdEquiv_coe_tmul,l2Product]

theorem l2Product_ae (f : L2Space E) (g : L2Space F) :
    l2Product E F f g =ᵐ[volume] fun p : EuclideanProd E F => f p.fst*g p.snd := by
  have hc := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (volumePreserving_ofLp E F) (volumePreserving_toLp E F)
    (Filter.Eventually.of_forall fun _ => rfl) (Lp.prodMul f g)
  have hp := (volumePreserving_ofLp E F).quasiMeasurePreserving.tendsto_ae (Lp.coeFn_prodMul f g)
  filter_upwards [hc,hp] with p hcp hpp
  exact hcp.trans hpp

theorem norm_l2Product (f : L2Space E) (g : L2Space F) :
    ‖l2Product E F f g‖=‖f‖*‖g‖ :=
  ((productL2Equiv E F).norm_map _).trans (Lp.norm_prodMul f g)

#print axioms productL2Equiv
#print axioms l2TensorUnitary
#print axioms l2Product_ae
#print axioms norm_l2Product

end Cantor.EuclideanTensor
