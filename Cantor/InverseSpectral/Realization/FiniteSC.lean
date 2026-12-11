module

public import Cantor.InverseSpectral.Realization.FiniteQuasimomentum
public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Boundary
public import Mathlib.Tactic.FinCases

/-! # Exact Schwarz–Christoffel boundary bridge for the finite primitive

At zero and the two physical endpoints the exponents are -1/2; at the
constructed critical root they are +1. All prevertices are proved distinct.
The genuine canonical boundary limits and their continuity therefore apply
to the already constructed univalent primitive.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter Set TauCeti UpperHalfPlane
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

def criticalPrevertex : Option (Fin N × Fin 3) → ℝ
  | none => 0
  | some (j,i) => if i=0 then D.left j else if i=1 then D.criticalRoot j else D.right j

def criticalExponent (_D : FiniteGapData N) : Option (Fin N × Fin 3) → ℝ
  | none => -1/2
  | some (_,i) => if i=1 then 1 else -1/2

theorem criticalPrevertex_some_mem (j : Fin N) (i : Fin 3) :
    D.criticalPrevertex (some (j,i))∈Icc (D.left j) (D.right j) := by
  fin_cases i
  · simp [criticalPrevertex,(D.width_pos j).le]
  · simpa [criticalPrevertex] using
      Ioo_subset_Icc_self (D.criticalRoot_mem j)
  · simp [criticalPrevertex,(D.width_pos j).le]

theorem criticalPrevertex_injective : Function.Injective D.criticalPrevertex := by
  intro u v huv
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some v =>
      have h := (D.left_pos v.1).trans_le (D.criticalPrevertex_some_mem v.1 v.2).1
      change (0 : ℝ)=D.criticalPrevertex (some v) at huv
      linarith
  | some u =>
    cases v with
    | none =>
      have h := (D.left_pos u.1).trans_le (D.criticalPrevertex_some_mem u.1 u.2).1
      change D.criticalPrevertex (some u)=0 at huv
      linarith
    | some v =>
      obtain ⟨j,i⟩ := u
      obtain ⟨k,l⟩ := v
      have hjk : j=k := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt|hgt
        · have h := (D.criticalPrevertex_some_mem j i).2.trans_lt
            ((D.separated j k hlt).trans_le (D.criticalPrevertex_some_mem k l).1)
          exact h.ne huv
        · have h := (D.criticalPrevertex_some_mem k l).2.trans_lt
            ((D.separated k j hgt).trans_le (D.criticalPrevertex_some_mem j i).1)
          exact h.ne huv.symm
      subst k
      have hil : i=l := by
        fin_cases i <;> fin_cases l <;> simp [criticalPrevertex] at huv ⊢
        all_goals linarith [(D.criticalRoot_mem j).1,(D.criticalRoot_mem j).2,D.width_pos j]
      subst l
      rfl

theorem criticalExponent_gt (u : Option (Fin N × Fin 3)) : -1<D.criticalExponent u := by
  cases u with
  | none => norm_num [criticalExponent]
  | some u => obtain ⟨j,i⟩ := u; fin_cases i <;> norm_num [criticalExponent]

theorem criticalExponent_sum_gt (x : ℝ) :
    -1<∑u with D.criticalPrevertex u=x, D.criticalExponent u := by
  classical
  by_cases hx : ∃u, D.criticalPrevertex u=x
  · obtain ⟨u,rfl⟩ := hx
    have hfilter : Finset.univ.filter (fun v => D.criticalPrevertex v=D.criticalPrevertex u)={u} := by
      ext v
      simp [D.criticalPrevertex_injective.eq_iff]
    rw [hfilter,Finset.sum_singleton]
    exact D.criticalExponent_gt u
  · have hfilter : Finset.univ.filter (fun v => D.criticalPrevertex v=x)=∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      exact fun u _ h => hx ⟨u,h⟩
    rw [hfilter,Finset.sum_empty]
    norm_num

theorem criticalSCIntegrand_eq_exp {z : ℂ} (hz : 0<z.im) :
    schwarzChristoffelIntegrand D.criticalPrevertex D.criticalExponent z=
      Complex.exp (D.criticalDifferentialLog z) := by
  rw [schwarzChristoffelIntegrand_eq_exp_sum_log]
  · congr 1
    simp only [Fintype.sum_option,Fintype.sum_prod_type,criticalPrevertex,criticalExponent,
      sub_zero,Fin.sum_univ_succ]
    norm_num
    rw [criticalDifferentialLog]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j _
      ring
  · intro u heq
    have him := congrArg Complex.im heq
    simp at him
    exact hz.ne' him

theorem quasimomentumPrimitive_eq_SC {z : ℂ} (hz : 0<z.im) :
    D.quasimomentumPrimitive z=
      schwarzChristoffelPrimitive D.criticalPrevertex D.criticalExponent ⟨I,by simp⟩ z/2 := by
  have h := eqOn_schwarzChristoffelPrimitive D.criticalPrevertex D.criticalExponent
    ⟨I,by simp⟩ (g := fun w => 2*D.quasimomentumPrimitive w) (by
      intro w hw
      convert (D.hasDerivAt_quasimomentumPrimitive hw).const_mul 2 using 1
      rw [D.criticalSCIntegrand_eq_exp hw,criticalDifferential]
      ring) (by simp [quasimomentumPrimitive,wedgeIntegral]) hz
  dsimp only at h
  rw [← h]
  ring

def quasimomentumBoundary (x : ℝ) : ℂ :=
  schwarzChristoffelBoundary D.criticalPrevertex D.criticalExponent ⟨I,by simp⟩ x/2

theorem tendsto_quasimomentumPrimitive_boundary (x : ℝ) :
    Tendsto D.quasimomentumPrimitive (𝓝[upperHalfPlaneSet] (x : ℂ))
      (𝓝 (D.quasimomentumBoundary x)) := by
  have h := (tendsto_schwarzChristoffelPrimitive_boundary D.criticalPrevertex
    D.criticalExponent ⟨I,by simp⟩ x (D.criticalExponent_sum_gt x)).div_const 2
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (D.quasimomentumPrimitive_eq_SC hz).symm

theorem continuous_quasimomentumBoundary : Continuous D.quasimomentumBoundary := by
  have h := continuousOn_schwarzChristoffelBoundary_of_exponent_sum_gt_neg_one
    D.criticalPrevertex D.criticalExponent ⟨I,by simp⟩
    (s := univ) (fun x _ => D.criticalExponent_sum_gt x)
  exact (continuousOn_univ.mp h).div_const 2

#print axioms criticalPrevertex_some_mem
#print axioms criticalPrevertex_injective
#print axioms criticalExponent_gt
#print axioms criticalExponent_sum_gt
#print axioms criticalSCIntegrand_eq_exp
#print axioms quasimomentumPrimitive_eq_SC
#print axioms tendsto_quasimomentumPrimitive_boundary
#print axioms continuous_quasimomentumBoundary

end Cantor.InverseSpectral.Realization.FiniteGapData
