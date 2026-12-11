module

public import Cantor.InverseSpectral.InfiniteAbel.FirstKindBoundary
public import Cantor.InverseSpectral.Realization.AbelianGapPeriod

/-! # Exact first-kind gap periods from the actual angular FTC

This reuses the actual half-period moment identity proved in
`AbelianGapPeriod`, retaining its sheet sign and factor one half.
The first-kind primitive, boundary derivative and endpoint continuity
are the genuine constructions in `FirstKindBoundary`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter MeasureTheory Set TauCeti UpperHalfPlane
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem hasDerivAt_firstKindBoundary_gap_im (i : ℕ) (j : Fin N) {x : ℝ}
    (hx : x∈Ioo (D.left j) (D.right j)) :
    HasDerivAt (fun t:ℝ=>(D.firstKindBoundary i t).im)
      (-D.criticalGapSign j*x^i*schwarzChristoffelDensity D.criticalPrevertex D.abelianExponent x) x := by
  have h:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
    (D.hasDerivAt_firstKindBoundary i (D.abelianPrevertex_ne_gap j hx))
  simpa only [Complex.imCLM_apply,Function.comp_def,D.firstKindBoundaryIntegrand_gap i j hx,
    Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero,mul_zero,zero_mul,zero_add,neg_one_mul,neg_mul,one_mul] using! h

theorem hasDerivAt_firstKindBoundary_node_im (i j : Fin N) {theta : ℝ}
    (htheta : theta∈Ioo 0 Real.pi) :
    HasDerivAt (fun t:ℝ=>(D.firstKindBoundary i.val (D.node j t)).im)
      (-D.criticalGapSign j*D.momentDensity i j theta) theta := by
  have hder:=(D.hasDerivAt_firstKindBoundary_gap_im i.val j
    (D.node_mem_Ioo_of_angle j htheta.1 htheta.2)).comp theta (D.hasDerivAt_node j theta)
  convert hder using 1
  · rfl
  · change -D.criticalGapSign j*((D.node j theta)^i.val*D.branchWeight j theta)=_
    linear_combination (-D.criticalGapSign j*(D.node j theta)^i.val)*
      (D.abelianSCDensity_node_pullback j htheta).symm

theorem firstKind_gap_period (i j : Fin N) :
    (D.firstKindBoundary i.val (D.right j)).im-(D.firstKindBoundary i.val (D.left j)).im=
      -D.criticalGapSign j*D.periodMatrix i j/2 := by
  have hc : Continuous (fun t:ℝ=>(D.firstKindBoundary i.val (D.node j t)).im):=
    Complex.continuous_im.comp ((D.continuous_firstKindBoundary i.val).comp (D.continuous_node j))
  have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hc.continuousOn
    (fun theta ht=>D.hasDerivAt_firstKindBoundary_node_im i j ht)
    ((continuous_const.mul (D.continuous_momentDensity i j)).intervalIntegrable 0 Real.pi)
  rw [D.node_zero,D.node_pi,intervalIntegral.integral_const_mul,D.momentDensity_half_period] at hftc
  linear_combination -hftc

#print axioms hasDerivAt_firstKindBoundary_gap_im
#print axioms hasDerivAt_firstKindBoundary_node_im
#print axioms firstKind_gap_period

end Cantor.InverseSpectral.Realization.FiniteGapData
