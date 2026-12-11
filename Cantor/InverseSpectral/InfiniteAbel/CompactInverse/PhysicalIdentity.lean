module

public import Cantor.InverseSpectral.InfiniteAbel.CompactInverse.PhysicalTerms

/-! # Exact finite physical identity with retained labels

The full product inverse restricts to the genuine intrinsic finite Abel
inverse. The already checked intrinsic physical-flow identity then gives
the actual finite Schrödinger potential, with frequencies -u_j/pi and
the original all-lower-endpoint phase. Tail coordinates never enter the
finite trace.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Filter Set
open Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.FiniteGapData
open scoped Topology BigOperators BoundedContinuousFunction

theorem finiteProduct_physical_trace {N : ℕ} (D : FiniteGapData N) (perm : Fin N ≃ Fin N)
    (omega : ℕ → ℝ)
    (hfreq : ∀ i : Fin N, omega ((perm.symm i).val) = -D.finiteSlitBase i/Real.pi) (x : ℝ) :
    (∑ j : Fin N, (D.right (perm j)-D.left (perm j))*
      ((finiteProductAbelHomeomorph D perm).symm (productCharacterFlow omega x) j.val).cos) =
      D.finiteTracePotential (physicalDirection N) x := by
  have hr := finiteProductAbelInverse_restrict D perm (productCharacterFlow omega x)
  have hflow : (fun i : Fin N => productCharacterFlow omega x ((perm.symm i).val)) =
      finiteTorusFlow (fun i => -D.finiteSlitBase i/Real.pi) x := by
    funext i
    change ((omega ((perm.symm i).val)*x : ℝ) : AddCircle (1 : ℝ)) = _
    rw [hfreq]
    rfl
  change (fun i : Fin N => (finiteProductAbelHomeomorph D perm).symm
    (productCharacterFlow omega x) ((perm.symm i).val)) = _ at hr
  rw [hflow] at hr
  rw [D.finiteTracePotential_eq_intrinsicSlitFlow]
  change _ = ∑ i : Fin N, (D.left i+D.right i-2*gapNode (D.left i) (D.right i)
    (D.finiteIntrinsicAbelHomeomorph.symm
      (finiteTorusFlow (fun i => -D.finiteSlitBase i/Real.pi) x) i))
  rw [← perm.sum_comp (fun i => D.left i+D.right i-2*gapNode (D.left i) (D.right i)
    (D.finiteIntrinsicAbelHomeomorph.symm
      (finiteTorusFlow (fun i => -D.finiteSlitBase i/Real.pi) x) i))]
  apply Finset.sum_congr rfl
  intro j _
  have hj := congrFun hr (perm j)
  simp only [Equiv.symm_apply_apply] at hj
  rw [hj, gapNode_trace]

theorem finiteProduct_physical_trace_terms {N : ℕ} (D : FiniteGapData N)
    (perm : Fin N ≃ Fin N) (omega : ℕ → ℝ)
    (hfreq : ∀ i : Fin N, omega ((perm.symm i).val) = -D.finiteSlitBase i/Real.pi) :
    (∑ j : Fin N, inverseTraceTerm (finiteProductAbelHomeomorph D perm) omega
      (D.right (perm j)-D.left (perm j)) j.val) =
      D.finiteTracePotential (physicalDirection N) := by
  ext x
  simp only [sum_apply]
  exact finiteProduct_physical_trace D perm omega hfreq x

#print axioms finiteProduct_physical_trace
#print axioms finiteProduct_physical_trace_terms

end Cantor.InverseSpectral.InfiniteAbel
