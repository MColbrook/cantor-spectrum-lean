module

public import Cantor.InverseSpectral.Comb.SlitSideInverse
public import Cantor.InverseSpectral.Comb.CorrectedTransition.PhysicalFibers
public import Cantor.InverseSpectral.Realization.FiniteBoundaryDerivative

/-! # Actual inverse access to both physical sides of a finite slit

The genuine Schwarz--Christoffel boundary derivative is nonzero and has
the correct orientation on each physical half-gap. The proved local
reflection/image theorem therefore gives the full, tangentially valid
inverse limit from the corresponding side of the actual slit.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Comb
open scoped Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem tendsto_actual_inverse_left_half_gap (j : Fin N) {x : ℝ}
    (hx : x ∈ Ioo (D.left j) (D.criticalRoot j)) :
    Tendsto (invFunOn D.finiteQuasimomentumExtension upperHalfPlaneSet)
      (𝓝[{w : ℂ | w.re < D.finiteSlitBase j}] (D.finiteQuasimomentumExtension (x:ℂ)))
      (𝓝 (x:ℂ)) := by
  have hxgap : x ∈ Ioo (D.left j) (D.right j) :=
    ⟨hx.1,hx.2.trans (D.criticalRoot_mem j).2⟩
  let R : ℝ := min (x-D.left j) (D.right j-x)/2
  have hR : 0 < R := half_pos (lt_min (sub_pos.mpr hxgap.1) (sub_pos.mpr hxgap.2))
  let density := schwarzChristoffelDensity D.criticalPrevertex D.criticalExponent x
  have hdensity : 0 < density := schwarzChristoffelDensity_pos _ _ (by
    intro k hk heq
    exact D.criticalPrevertex_free_left j k (heq ▸ hx))
  have htrace : HasDerivAt (fun t : ℝ => D.finiteQuasimomentumExtension (t:ℂ))
      ((density:ℂ)*I/2) x := by
    simpa only [D.finiteQuasimomentumExtension_ofReal,finiteQuasimomentumBoundary]
      using (D.hasDerivAt_quasimomentumBoundary_left j hx).sub_const (D.quasimomentumBoundary 0)
  have hline (t : ℝ) (ht : |t-x| < R) :
      ((-I)*(D.finiteQuasimomentumExtension (t:ℂ)-D.finiteQuasimomentumExtension (x:ℂ))).im = 0 := by
    have hdist := abs_lt.mp ht
    have hRa : R ≤ (x-D.left j)/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hRb : R ≤ (D.right j-x)/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have htgap : t ∈ Icc (D.left j) (D.right j) := by constructor <;> linarith
    have htx := (D.finiteBoundary_mem_slit j htgap).1
    have hxx := (D.finiteBoundary_mem_slit j (Ioo_subset_Icc_self hxgap)).1
    simp only [D.finiteQuasimomentumExtension_ofReal,neg_mul,Complex.neg_im,
      Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,Complex.sub_re,htx,hxx,sub_self,neg_zero]
  have hder : (-I)*((density:ℂ)*I/2) = ((density/2:ℝ):ℂ) := by push_cast; ring_nf; norm_num
  have h := tendsto_inverse_from_oriented_boundary_side hR (half_pos hdensity)
    D.continuousOn_finiteQuasimomentumExtension
    (fun z hz => (D.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt)
    D.finiteQuasimomentumExtension_bijOn.injOn hline htrace hder
  have hxre : (D.finiteQuasimomentumExtension (x:ℂ)).re = D.finiteSlitBase j := by
    simpa only [D.finiteQuasimomentumExtension_ofReal] using
      (D.finiteBoundary_mem_slit j (Ioo_subset_Icc_self hxgap)).1
  simpa only [neg_mul,Complex.neg_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add,Complex.sub_re,hxre,neg_sub,sub_pos] using h

theorem tendsto_actual_inverse_right_half_gap (j : Fin N) {x : ℝ}
    (hx : x ∈ Ioo (D.criticalRoot j) (D.right j)) :
    Tendsto (invFunOn D.finiteQuasimomentumExtension upperHalfPlaneSet)
      (𝓝[{w : ℂ | D.finiteSlitBase j < w.re}] (D.finiteQuasimomentumExtension (x:ℂ)))
      (𝓝 (x:ℂ)) := by
  have hxgap : x ∈ Ioo (D.left j) (D.right j) :=
    ⟨(D.criticalRoot_mem j).1.trans hx.1,hx.2⟩
  let R : ℝ := min (x-D.left j) (D.right j-x)/2
  have hR : 0 < R := half_pos (lt_min (sub_pos.mpr hxgap.1) (sub_pos.mpr hxgap.2))
  let density := schwarzChristoffelDensity D.criticalPrevertex D.criticalExponent x
  have hdensity : 0 < density := schwarzChristoffelDensity_pos _ _ (by
    intro k hk heq
    exact D.criticalPrevertex_free_right j k (heq ▸ hx))
  have htrace : HasDerivAt (fun t : ℝ => D.finiteQuasimomentumExtension (t:ℂ))
      ((density:ℂ)*(-I)/2) x := by
    simpa only [D.finiteQuasimomentumExtension_ofReal,finiteQuasimomentumBoundary]
      using (D.hasDerivAt_quasimomentumBoundary_right j hx).sub_const (D.quasimomentumBoundary 0)
  have hline (t : ℝ) (ht : |t-x| < R) :
      (I*(D.finiteQuasimomentumExtension (t:ℂ)-D.finiteQuasimomentumExtension (x:ℂ))).im = 0 := by
    have hdist := abs_lt.mp ht
    have hRa : R ≤ (x-D.left j)/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hRb : R ≤ (D.right j-x)/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have htgap : t ∈ Icc (D.left j) (D.right j) := by constructor <;> linarith
    have htx := (D.finiteBoundary_mem_slit j htgap).1
    have hxx := (D.finiteBoundary_mem_slit j (Ioo_subset_Icc_self hxgap)).1
    simp only [D.finiteQuasimomentumExtension_ofReal,Complex.mul_im,Complex.I_re,
      Complex.I_im,zero_mul,one_mul,zero_add,Complex.sub_re,htx,hxx,sub_self]
  have hder : I*((density:ℂ)*(-I)/2) = ((density/2:ℝ):ℂ) := by push_cast; ring_nf; norm_num
  have h := tendsto_inverse_from_oriented_boundary_side hR (half_pos hdensity)
    D.continuousOn_finiteQuasimomentumExtension
    (fun z hz => (D.hasDerivAt_finiteQuasimomentumExtension hz).differentiableAt.differentiableWithinAt)
    D.finiteQuasimomentumExtension_bijOn.injOn hline htrace hder
  have hxre : (D.finiteQuasimomentumExtension (x:ℂ)).re = D.finiteSlitBase j := by
    simpa only [D.finiteQuasimomentumExtension_ofReal] using
      (D.finiteBoundary_mem_slit j (Ioo_subset_Icc_self hxgap)).1
  simpa only [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,
    Complex.sub_re,hxre,sub_pos] using h

#print axioms tendsto_actual_inverse_left_half_gap
#print axioms tendsto_actual_inverse_right_half_gap

end Cantor.InverseSpectral.Realization.FiniteGapData
