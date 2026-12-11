module

public import Cantor.InverseSpectral.InfiniteAbel.KernelBoundaryModulus.GreenLogs
public import Cantor.InverseSpectral.InfiniteAbel.KernelCompactification

/-! # Exact source modulus and the actual divisor Cauchy transform

The identity is cross-multiplied. Thus no nonvanishing transform or
division by a boundary value is assumed. The exponential contains the
actual reference and signed-node real Green logarithms.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem sourceKernelBranch_norm_sq (theta : Divisors ℕ) (z : ℂ) :
    ‖d.sourceKernelBranch hE hmin hU theta z‖^2=
      ‖d.greenRationalProduct hE hmin hU theta z‖*
        Real.exp ((d.referenceGreenLog hE hmin hU z).re+(d.nodeGreenLog hE hmin hU theta z).re) := by
  calc
    _=‖d.sourceKernelBranch hE hmin hU theta z^2‖ := (norm_pow _ _).symm
    _=_ := by
      rw [d.sourceKernelBranch_sq hE hmin hU,norm_mul,norm_mul,
        referenceGreenProduct,Complex.norm_exp,Complex.norm_exp,Real.exp_add]
      ring

theorem sourceCompactBranch_cauchy_modulus_identity
    (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    (theta : Divisors ℕ) {mu : Measure (compactSpectrum E)} (nu : Measure ℝ)
    (hprod : ∀z : ℂ,z.im≠0 → resolventTransform nu z=
      (∏'j,(z-(d.compactDivisorNode theta j : ℂ))/(z-(d.compactGreenReference hE hmin hU j : ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z)
    {w : ℂ} (hw : w.im≠0) :
    ‖d.sourceCompactBranch hE hmin hU theta w‖^2*
        ‖resolventTransform (compactCauchyMeasure mu) w‖=
      ‖resolventTransform nu w‖*
        Real.exp ((d.referenceGreenLog hE hmin hU (kelvinCoordinate w)).re+
          (d.nodeGreenLog hE hmin hU theta (kelvinCoordinate w)).re) := by
  have hw0 : w≠0 := fun heq=>hw (by rw [heq,zero_im])
  have hR := d.greenRationalProduct_eq_compact_product hE hmin hU hgap theta
    (kelvinCoordinate_not_mem_ray_of_im_ne_zero hw) (kelvinCoordinate_ne_negative_one hw0)
  have hcoord : (kelvinCoordinate w+1)⁻¹=w := by simp only [kelvinCoordinate,sub_add_cancel,inv_inv]
  rw [hcoord] at hR
  have hnu : resolventTransform nu w=d.greenRationalProduct hE hmin hU theta (kelvinCoordinate w)*
      resolventTransform (compactCauchyMeasure mu) w := by
    rw [hprod w hw,hR]
    rfl
  change ‖d.sourceKernelBranch hE hmin hU theta (kelvinCoordinate w)‖^2*_= _
  rw [d.sourceKernelBranch_norm_sq hE hmin hU,hnu,norm_mul]
  ring

#print axioms sourceKernelBranch_norm_sq
#print axioms sourceCompactBranch_cauchy_modulus_identity

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
