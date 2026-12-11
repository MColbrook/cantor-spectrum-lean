module

public import Cantor.InverseSpectral.Realization.FiniteAbelInverse

/-! # Exact lattice equivariance of the constructed finite Abel inverse -/

@[expose] public section

noncomputable section

namespace Cantor.InverseSpectral.Realization

open Matrix MeasureTheory Set Filter
open scoped BigOperators ENNReal Real

theorem periodic_primitive_add_zsmul {g : ℝ → ℝ} (hg : Continuous g)
    {T : ℝ} (hp : Function.Periodic g T) (t : ℝ) (n : ℤ) :
    (∫ s in (0 : ℝ)..(t+n • T), g s) =
      (∫ s in (0 : ℝ)..t, g s)+n • (∫ s in (0 : ℝ)..T, g s) := by
  have h := (hp.zsmul n).intervalIntegral_add_eq_add 0 t (fun a b => hg.intervalIntegrable a b)
  have hn := hp.intervalIntegral_add_zsmul_eq n 0 (fun a b => hg.intervalIntegrable a b)
  simp only [zero_add] at h hn
  rw [h,hn]

namespace FiniteGapData

variable {N : ℕ} (D : FiniteGapData N)

def anglePeriod (_D : FiniteGapData N) (n : Fin N → ℤ) : Fin N → ℝ := fun j => n j • (2*Real.pi)

def periodVector (n : Fin N → ℤ) : Fin N → ℝ :=
  D.periodMatrix.mulVec (fun j => (n j : ℝ))

theorem abelMap_add_anglePeriod (theta : Fin N → ℝ) (n : Fin N → ℤ) :
    D.abelMap (theta+D.anglePeriod n)=D.abelMap theta+D.periodVector n := by
  ext i
  simp only [abelMap, Pi.add_apply, anglePeriod]
  simp_rw [periodic_primitive_add_zsmul (D.continuous_momentDensity i _)
    (D.periodic_momentDensity i _), ← D.periodMatrix_apply]
  rw [Finset.sum_add_distrib]
  congr 1
  simp only [periodVector, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  simp [zsmul_eq_mul, mul_comm]

theorem abelInverse_add_periodVector (x : Fin N → ℝ) (n : Fin N → ℤ) :
    D.abelHomeomorph.symm (x+D.periodVector n)=D.abelHomeomorph.symm x+D.anglePeriod n := by
  apply D.abelHomeomorph.injective
  rw [D.abelHomeomorph.apply_symm_apply, abelHomeomorph_apply,
    D.abelMap_add_anglePeriod, D.abelMap_inverse]

def divisorTrace (theta : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, (D.left j+D.right j-2*D.node j (theta j))

theorem continuous_divisorTrace : Continuous D.divisorTrace := by
  unfold divisorTrace
  apply continuous_finsetSum
  intro j _
  exact continuous_const.sub ((D.continuous_node j).comp (continuous_apply j) |>.const_mul 2)

theorem divisorTrace_add_anglePeriod (theta : Fin N → ℝ) (n : Fin N → ℤ) :
    D.divisorTrace (theta+D.anglePeriod n)=D.divisorTrace theta := by
  unfold divisorTrace
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.add_apply, anglePeriod, (D.periodic_node j).zsmul (n j) (theta j)]

theorem divisorTrace_abs_le (theta : Fin N → ℝ) :
    |D.divisorTrace theta|≤∑ j : Fin N, (D.right j-D.left j) := by
  unfold divisorTrace
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  have h := D.node_mem_Icc j (theta j)
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]

#print axioms abelMap_add_anglePeriod
#print axioms abelInverse_add_periodVector
#print axioms continuous_divisorTrace
#print axioms divisorTrace_add_anglePeriod
#print axioms divisorTrace_abs_le

end FiniteGapData

#print axioms periodic_primitive_add_zsmul

end Cantor.InverseSpectral.Realization
