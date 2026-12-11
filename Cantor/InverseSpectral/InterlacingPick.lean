module

public import Cantor.InverseSpectral.InterlacingExpansion
public import Cantor.InverseSpectral.Realization.InitialWeyl

/-! # The actual lower-endpoint finite-gap rational function is strictly Pick

The ordered actual gaps supply interlacing nodes 0,b₁,…,bₙ and zeros
a₁,…,aₙ. The proved positive Cauchy expansion applies without any extra
assumption on the spectral-curve quotient or its initial divisor data.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Cantor.InverseSpectral Polynomial
open scoped BigOperators

variable {N : ℕ} (D : FiniteGapData N)

theorem initial_node_lt_left (i : Fin N) :
    Fin.cases 0 D.right i.castSucc < D.left i := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact D.left_pos 0
    · change D.right j.castSucc < D.left j.succ
      exact D.separated _ _ (by simp)

def lowerEndpointInterlacing : InterlacingData N where
  node := Fin.cases 0 D.right
  zero := D.left
  node_strictMono := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    change Fin.cases 0 D.right i.castSucc < D.right i
    exact (D.initial_node_lt_left i).trans (D.width_pos i)
  between := by
    intro i
    exact ⟨D.initial_node_lt_left i,D.width_pos i⟩

theorem initial_nodePolynomial_eval (z : ℂ) :
    D.lowerEndpointInterlacing.nodePolynomial.eval z=
      z*∏ j : Fin N, (z-(D.right j:ℂ)) := by
  rw [InterlacingData.nodePolynomial,Lagrange.eval_nodal,Fin.prod_univ_succ]
  simp only [lowerEndpointInterlacing,Fin.cases_zero,Complex.ofReal_zero,sub_zero,
    Fin.cases_succ]

theorem initial_zeroPolynomial_eval (z : ℂ) :
    D.lowerEndpointInterlacing.zeroPolynomial.eval z=
      ∏ j : Fin N, (z-(D.left j:ℂ)) := by
  rw [InterlacingData.zeroPolynomial,Lagrange.eval_nodal]
  rfl

theorem initialRational_eq_interlacing {z : ℂ} (hz : z.im≠0) :
    D.initialRational z = D.lowerEndpointInterlacing.nodePolynomial.eval z/
      D.lowerEndpointInterlacing.zeroPolynomial.eval z := by
  rw [initialRational,D.complexCurve_eq_prod,D.greenNumerator_eq_prod,
    D.initial_nodePolynomial_eval,D.initial_zeroPolynomial_eval]
  simp_rw [D.divisor_zero]
  rw [Finset.prod_mul_distrib]
  have ha : (∏ j : Fin N, (z-(D.left j:ℂ)))≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => complex_sub_ofReal_ne_zero hz _)
  field_simp [ha]

theorem initialRational_im_pos {z : ℂ} (hz : 0<z.im) :
    0<(D.initialRational z).im := by
  rw [D.initialRational_eq_interlacing hz.ne']
  exact D.lowerEndpointInterlacing.quotient_im_pos hz

#print axioms initial_node_lt_left
#print axioms lowerEndpointInterlacing
#print axioms initial_nodePolynomial_eval
#print axioms initial_zeroPolynomial_eval
#print axioms initialRational_eq_interlacing
#print axioms initialRational_im_pos

end Cantor.InverseSpectral.Realization.FiniteGapData
