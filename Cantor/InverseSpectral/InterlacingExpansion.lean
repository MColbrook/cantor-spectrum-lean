module

public import Cantor.InverseSpectral.InterlacingWeights
public import Cantor.Operators.FiniteCauchyPick
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # Exact positive Cauchy expansion of an interlacing quotient

Mathlib's Lagrange interpolation theorem is applied to the actual product
polynomial of the zeros. Its barycentric expansion has the positive real
weights already proved from interlacing. Reciprocation therefore supplies
the strict Pick property of the actual rational quotient.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InterlacingData

open Polynomial Set Complex Cantor.Operators
open scoped BigOperators

variable {n : ℕ} (D : InterlacingData n)

def zeroPolynomial : ℂ[X] := Lagrange.nodal Finset.univ (fun i : Fin n => (D.zero i:ℂ))
def nodePolynomial : ℂ[X] := Lagrange.nodal Finset.univ (fun j : Fin (n+1) => (D.node j:ℂ))

theorem complex_weight (j : Fin (n+1)) :
    (D.weight j:ℂ) = Lagrange.nodalWeight Finset.univ
      (fun k : Fin (n+1) => (D.node k:ℂ)) j * D.zeroPolynomial.eval (D.node j:ℂ) := by
  rw [D.weight_eq_quotient]
  simp only [zeroPolynomial,Lagrange.eval_nodal,Lagrange.nodalWeight]
  push_cast
  rw [Finset.prod_inv_distrib]
  ring

theorem node_injOn : Set.InjOn (fun j : Fin (n+1) => (D.node j:ℂ))
    (↑(Finset.univ : Finset (Fin (n+1))) : Set (Fin (n+1))) := by
  intro i _ j _ hij
  exact D.node_strictMono.injective (Complex.ofReal_injective hij)

theorem zeroPolynomial_eq_interpolate : D.zeroPolynomial =
    Lagrange.interpolate Finset.univ (fun j : Fin (n+1) => (D.node j:ℂ))
      (fun j => D.zeroPolynomial.eval (D.node j:ℂ)) := by
  apply Lagrange.eq_interpolate D.node_injOn
  simp only [zeroPolynomial,Lagrange.degree_nodal,Finset.card_univ,Fintype.card_fin]
  exact_mod_cast Nat.lt_succ_self n

theorem quotient_expansion {z : ℂ} (hz : ∀ j, z≠(D.node j:ℂ)) :
    D.zeroPolynomial.eval z/D.nodePolynomial.eval z =
      finiteCauchyTransform D.node D.weight z := by
  have hnot : ∀ j∈(Finset.univ : Finset (Fin (n+1))), z≠(D.node j:ℂ) := fun j _ => hz j
  have hden : D.nodePolynomial.eval z≠0 := Lagrange.eval_nodal_not_at_node hnot
  apply (div_eq_iff hden).mpr
  have he := Lagrange.eval_interpolate_not_at_node
    (s:=Finset.univ) (v:=fun j : Fin (n+1) => (D.node j:ℂ))
    (fun j => D.zeroPolynomial.eval (D.node j:ℂ)) hnot
  rw [← D.zeroPolynomial_eq_interpolate] at he
  calc
    D.zeroPolynomial.eval z = D.nodePolynomial.eval z *
        ∑ j : Fin (n+1), Lagrange.nodalWeight Finset.univ
          (fun k : Fin (n+1) => (D.node k:ℂ)) j *
          (z-(D.node j:ℂ))⁻¹ * D.zeroPolynomial.eval (D.node j:ℂ) := he
    _ = D.nodePolynomial.eval z * finiteCauchyTransform D.node D.weight z := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [D.complex_weight j]
      simp only [div_eq_mul_inv]
      ring
    _ = finiteCauchyTransform D.node D.weight z * D.nodePolynomial.eval z := mul_comm _ _

theorem quotient_im_pos {z : ℂ} (hz : 0<z.im) :
    0 < (D.nodePolynomial.eval z/D.zeroPolynomial.eval z).im := by
  have hnodes : ∀ j, z≠(D.node j:ℂ) := by
    intro j heq
    have him := congrArg Complex.im heq
    simp only [Complex.ofReal_im] at him
    exact hz.ne' him
  have h := finiteCauchyTransform_inv_im_pos D.node D.weight D.weight_pos hz
  rw [← D.quotient_expansion hnodes,inv_div] at h
  exact h

#print axioms complex_weight
#print axioms zeroPolynomial_eq_interpolate
#print axioms quotient_expansion
#print axioms quotient_im_pos

end Cantor.InverseSpectral.InterlacingData
