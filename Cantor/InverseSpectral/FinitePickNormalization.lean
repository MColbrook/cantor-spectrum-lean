module

public import Cantor.InverseSpectral.FiniteNormalizationBounds
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Exact vanishing additive constant and uniform negative-ray normalization

The actual imaginary-axis values are purely imaginary. The finite
resolvent transform decays on that axis, forcing its real additive
constant to vanish. The physical gap budget then gives a uniform error
bound relative to the identity, and hence to the negative spectral ray.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter Set TauCeti MeasureTheory UpperHalfPlane
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem finitePickLift_imaginary_re_zero (y : ℝ) :
    (D.finitePickLift ((y:ℂ)*I)).re=0 := by
  rw [D.finitePickLift_of_re_nonneg (by simp)]
  exact D.finiteExtension_sq_re_zero (by simp)

theorem finitePickLift_constant_zero {mu : Measure ℝ} [IsFiniteMeasure mu] {alpha : ℝ}
    (hrep : ∀z∈upperHalfPlaneSet,
      D.finitePickLift z=(alpha:ℂ)+z+resolventTransform mu z) : alpha=0 := by
  have hbound (n : ℕ) : |alpha|≤mu.real univ/((n:ℝ)+1) := by
    let y : ℝ := (n:ℝ)+1
    have hy : 0<y := by dsimp [y];positivity
    have hi := congrArg Complex.re (hrep ((y:ℂ)*I) (by simpa using hy))
    simp only [D.finitePickLift_imaginary_re_zero,Complex.add_re,Complex.ofReal_re,
      Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero] at hi
    have heq : alpha= -(resolventTransform mu ((y:ℂ)*I)).re := by linarith
    rw [heq,abs_neg]
    apply (Complex.abs_re_le_norm _).trans
    have h := norm_resolventTransform_le (μ:=mu) (z:=(y:ℂ)*I) (by simpa using hy.ne')
    simpa [abs_of_pos hy,div_eq_mul_inv,mul_comm,y] using h
  have hlim : Tendsto (fun n : ℕ => mu.real univ/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,one_div,one_mul,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (mu.real univ))
  have hz : |alpha|≤0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Filter.Eventually.of_forall hbound)
  exact abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))

theorem exists_finitePickLift_exact_representation :
    ∃mu : Measure ℝ, IsFiniteMeasure mu ∧
      mu.real univ= -D.criticalFirstMoment ∧
      mu.real univ≤(∑j : Fin N, (D.right j-D.left j))/2 ∧
      ∀z∈upperHalfPlaneSet, D.finitePickLift z=z+resolventTransform mu z := by
  obtain ⟨mu,alpha,hfinite,hmass,hbudget,hrep⟩ := D.exists_finitePickLift_capacity_representation
  letI : IsFiniteMeasure mu := hfinite
  have ha := D.finitePickLift_constant_zero hrep
  refine ⟨mu,hfinite,hmass,hbudget,?_⟩
  simpa only [ha,Complex.ofReal_zero,zero_add] using hrep

theorem norm_finitePickLift_sub_id_le {G : ℝ}
    (hG : (∑j : Fin N, (D.right j-D.left j))≤G) {w : ℂ} (hw : 0<w.im) :
    ‖D.finitePickLift w-w‖≤G/(2*w.im) := by
  obtain ⟨mu,hfinite,hmass,hbudget,hrep⟩ := D.exists_finitePickLift_exact_representation
  letI : IsFiniteMeasure mu := hfinite
  rw [hrep w hw,add_sub_cancel_left]
  have hnorm := norm_resolventTransform_le (μ:=mu) (z:=w) hw.ne'
  rw [abs_of_pos hw] at hnorm
  calc
    _ ≤ w.im⁻¹*mu.real univ := hnorm
    _ ≤ w.im⁻¹*(G/2) := mul_le_mul_of_nonneg_left
      (hbudget.trans (div_le_div_of_nonneg_right hG (by norm_num))) (inv_nonneg.mpr hw.le)
    _ = _ := by ring

theorem norm_negative_boundary_sub_sqrt_le {G y : ℝ}
    (hG : (∑j : Fin N, (D.right j-D.left j))≤G) (hy : 0<y) :
    ‖D.finiteQuasimomentumBoundary (-(y^2))-(y:ℂ)*I‖≤G/(2*y) := by
  have h := D.norm_finitePickLift_sub_id_le hG (w:=(y:ℂ)*I) (by simpa using hy)
  have heq : ((y:ℂ)*I)^2=(-(y^2):ℝ) := by push_cast;ring_nf;simp
  rw [D.finitePickLift_of_re_nonneg (by simp),heq,D.finiteQuasimomentumExtension_ofReal] at h
  simpa using h

#print axioms finitePickLift_imaginary_re_zero
#print axioms finitePickLift_constant_zero
#print axioms exists_finitePickLift_exact_representation
#print axioms norm_finitePickLift_sub_id_le
#print axioms norm_negative_boundary_sub_sqrt_le

end Cantor.InverseSpectral.Realization.FiniteGapData
