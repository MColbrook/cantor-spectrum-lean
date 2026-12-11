module

public import Cantor.InverseSpectral.InfiniteAbel.FiniteOrientation

/-! # The literal finite harmonic Abel map is an actual homeomorphism

Source divisor angles and target character coordinates have different
periods. Canonical additive-circle rescaling handles that distinction.
Exact source and target critical-gap signs conjugate the proved actual
finite Abel homeomorphism to the literal two-sheet harmonic-coordinate
map. The equality is proved on every divisor, with actual circle winding.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Set
open Cantor.InverseSpectral.Realization
open scoped Topology BigOperators

def angleUnitHomeomorph : Real.Angle ≃ₜ AddCircle (1:ℝ) :=
  AddCircle.homeomorphAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero

def divisorUnitHomeomorph {N : ℕ} : Divisors (Fin N) ≃ₜ FiniteTorus N where
  toFun theta := fun j => angleUnitHomeomorph (theta j)
  invFun t := fun j => angleUnitHomeomorph.symm (t j)
  left_inv theta := by ext j;exact angleUnitHomeomorph.symm_apply_apply _
  right_inv t := by ext j;exact angleUnitHomeomorph.apply_symm_apply _
  continuous_toFun := continuous_pi (fun j => angleUnitHomeomorph.continuous.comp (continuous_apply j))
  continuous_invFun := continuous_pi (fun j => angleUnitHomeomorph.symm.continuous.comp (continuous_apply j))

theorem divisorUnitHomeomorph_angles {N : ℕ} (t : Fin N → ℝ) :
    divisorUnitHomeomorph (fun j => (t j:Real.Angle)) =
      torusProjection (fun j => t j/(2*Real.pi)) := by
  ext j
  change angleUnitHomeomorph (t j:Real.Angle) = (t j/(2*Real.pi):AddCircle (1:ℝ))
  simpa only [angleUnitHomeomorph,mul_one,div_eq_mul_inv] using!
    (AddCircle.homeomorphAddCircle_apply_mk (2*Real.pi) (1:ℝ)
      (by positivity) one_ne_zero (t j))

theorem divisorUnitHomeomorph_symm_projection {N : ℕ} (t : Fin N → ℝ) :
    divisorUnitHomeomorph.symm (torusProjection t) =
      fun j => ((2*Real.pi)*t j:Real.Angle) := by
  ext j
  change angleUnitHomeomorph.symm (t j:AddCircle (1:ℝ)) = ((2*Real.pi)*t j:Real.Angle)
  simpa only [angleUnitHomeomorph,inv_one,one_mul,mul_comm] using!
    (AddCircle.homeomorphAddCircle_symm_apply_mk (2*Real.pi) (1:ℝ)
      (by positivity) one_ne_zero (t j))

theorem coe_sum_unitCircle {J : Type*} (s : Finset J) (f : J → ℝ) :
    ((∑j∈s,f j:ℝ):AddCircle (1:ℝ)) = ∑j∈s,(f j:AddCircle (1:ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp only [Finset.sum_insert hj,AddCircle.coe_add,ih]

#print axioms angleUnitHomeomorph
#print axioms divisorUnitHomeomorph
#print axioms divisorUnitHomeomorph_angles
#print axioms divisorUnitHomeomorph_symm_projection
#print axioms coe_sum_unitCircle

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set
open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology BigOperators

variable {N : ℕ} (D : FiniteGapData N)

def finiteIntrinsicAbelHomeomorph : Divisors (Fin N) ≃ₜ FiniteTorus N :=
  ((D.intrinsicSignHomeomorph (A:=Real.Angle)).trans divisorUnitHomeomorph).trans
    (D.finiteAbelTorusHomeomorph.trans (D.intrinsicSignHomeomorph (A:=AddCircle (1:ℝ))))

theorem finiteIntrinsicAbelHomeomorph_angles (t : Fin N → ℝ) :
    D.finiteIntrinsicAbelHomeomorph (fun j => (t j:Real.Angle)) =
      D.intrinsicSign (torusProjection (D.periodEquiv.symm
        (D.abelMap (fun j => D.criticalGapSign j*t j)))) := by
  change D.intrinsicSign (D.finiteAbelTorusHomeomorph
    (divisorUnitHomeomorph (D.intrinsicSign (fun j => (t j:Real.Angle))))) = _
  rw [D.intrinsicSign_angles,divisorUnitHomeomorph_angles,D.finiteAbelTorusHomeomorph_projection]
  have heq : (2*Real.pi) • (fun j => D.criticalGapSign j*t j/(2*Real.pi)) =
      fun j => D.criticalGapSign j*t j := by
    ext j
    simp only [Pi.smul_apply,smul_eq_mul]
    field_simp
  rw [heq]

theorem finiteIntrinsicAbelMap_angles {t : Fin N → ℝ}
    (ht : ∀j,t j ∈ Ico 0 (2*Real.pi)) :
    D.finiteIntrinsicAbelMap (fun j => (t j:Real.Angle)) =
      D.intrinsicSign (torusProjection (D.periodEquiv.symm
        (D.abelMap (fun j => D.criticalGapSign j*t j)))) := by
  rw [D.intrinsicSign_torusProjection]
  ext k
  change (∑j : Fin N,gapCircleContribution (D.left j) (D.right j)
    (D.firstKindNormalizedBoundary k) (if k=j then 1 else 0) (t j:Real.Angle)) =
      ((D.criticalGapSign k*(D.periodEquiv.symm
        (D.abelMap (fun j => D.criticalGapSign j*t j))) k):AddCircle (1:ℝ))
  simp_rw [D.gapCircleContribution_eq_periodIntegral _ _ (ht _)]
  rw [← coe_sum_unitCircle]
  congr 1
  rw [D.signed_abelMap_period_component,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem finiteIntrinsicAbelMap_eq_homeomorph (theta : Divisors (Fin N)) :
    D.finiteIntrinsicAbelMap theta = D.finiteIntrinsicAbelHomeomorph theta := by
  letI : Fact (0<2*Real.pi) := ⟨by positivity⟩
  let t : Fin N → ℝ := fun j => (AddCircle.equivIco (2*Real.pi) 0 (theta j)).val
  have ht (j : Fin N) : t j ∈ Ico 0 (2*Real.pi) := by
    simpa only [zero_add] using (AddCircle.equivIco (2*Real.pi) 0 (theta j)).property
  have heq : theta = fun j => (t j:Real.Angle) := by
    ext j
    exact AddCircle.coe_equivIco.symm
  rw [heq]
  exact (D.finiteIntrinsicAbelMap_angles ht).trans (D.finiteIntrinsicAbelHomeomorph_angles t).symm

theorem bijective_finiteIntrinsicAbelMap : Function.Bijective D.finiteIntrinsicAbelMap := by
  have heq : D.finiteIntrinsicAbelMap = D.finiteIntrinsicAbelHomeomorph :=
    funext D.finiteIntrinsicAbelMap_eq_homeomorph
  rw [heq]
  exact D.finiteIntrinsicAbelHomeomorph.bijective

#print axioms finiteIntrinsicAbelHomeomorph
#print axioms finiteIntrinsicAbelHomeomorph_angles
#print axioms finiteIntrinsicAbelMap_angles
#print axioms finiteIntrinsicAbelMap_eq_homeomorph
#print axioms bijective_finiteIntrinsicAbelMap

end Cantor.InverseSpectral.Realization.FiniteGapData
