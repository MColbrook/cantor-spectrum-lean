module

public import Cantor.EuclideanTensor.ProductGraph
public import Cantor.TensorSpectrum.TensorSum
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal

/-!
# Actual Euclidean Schrödinger operators are the closed tensor sums

The unitary, H² pure-product graph inclusion, and closed tensor-sum graph
characterization are all proved. Self-adjoint maximality then identifies the
operators on their full domains, not merely on test functions.
-/

@[expose] public noncomputable section

namespace Cantor.EuclideanTensor

open Cantor.Operators Cantor.TensorSpectrum UniformSpace
open scoped TensorProduct BoundedContinuousFunction

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem tensorSum_eq_schrodinger_conj (V : E→ᵇℝ) (W : F→ᵇℝ) :
    tensorSum (schrodinger V) (schrodinger W)
      (schrodinger_isSelfAdjoint E V) (schrodinger_isSelfAdjoint F W)=
    (schrodinger (separatedPotential V W)).conj (l2TensorUnitary E F).symm.toLinearEquiv := by
  have hC := (schrodinger_isSelfAdjoint (EuclideanProd E F)
    (separatedPotential V W)).conj (l2TensorUnitary E F).symm
  apply LinearPMap.eq_of_le_of_isSelfAdjoint
    (tensorSum_isSelfAdjoint _ _ _ _) hC
  apply LinearPMap.le_graph_iff.mp
  rw [tensorSum_graph]
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro p ⟨⟨f,g⟩,rfl⟩
    dsimp only
    apply (LinearPMap.mem_graph_conj_iff (A:=schrodinger (separatedPotential V W))
      (e:=(l2TensorUnitary E F).symm.toLinearEquiv)).mpr
    change (l2TensorUnitary E F _,l2TensorUnitary E F _) ∈ _
    simp only [map_add,l2TensorUnitary_tmul]
    exact schrodinger_l2Product_graph V W f g
  · exact hC.isClosed

theorem schrodinger_separated_eq_tensorSum (V : E→ᵇℝ) (W : F→ᵇℝ) :
    schrodinger (separatedPotential V W)=
      (tensorSum (schrodinger V) (schrodinger W)
        (schrodinger_isSelfAdjoint E V) (schrodinger_isSelfAdjoint F W)).conj
          (l2TensorUnitary E F).toLinearEquiv := by
  have h := congrArg (fun A => A.conj (l2TensorUnitary E F).toLinearEquiv)
    (tensorSum_eq_schrodinger_conj V W)
  simpa only [LinearIsometryEquiv.toLinearEquiv_symm,LinearPMap.conj_symm_conj] using h.symm

#print axioms tensorSum_eq_schrodinger_conj
#print axioms schrodinger_separated_eq_tensorSum

end Cantor.EuclideanTensor
