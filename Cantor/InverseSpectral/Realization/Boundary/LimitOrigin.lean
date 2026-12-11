module

public import Cantor.InverseSpectral.Realization.Boundary.LimitBoundary
public import Cantor.InverseSpectral.FinitePickNormalization

/-! # The constructed Pick-limit origin on the negative spectral ray

The actual finite Martin modulus near spectral zero controls the entire
Pick value on the imaginary axis. Passing through actual interior Pick
convergence proves that the limiting lift tends to zero there. This is a
proved origin approach, not a boundary normalization premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane TauCeti InnerProductSpace MeasureTheory Metric
open scoped Topology BigOperators

theorem norm_eq_im_of_re_zero {z : ℂ} (hre : z.re=0) (him : 0≤z.im) : ‖z‖=z.im := by
  have heq : z=(z.im:ℂ)*I := Complex.ext (by simp [hre]) (by simp)
  calc
    ‖z‖ = ‖(z.im:ℂ)*I‖ := congrArg norm heq
    _ = z.im := by simp [norm_mul,abs_of_nonneg him]

theorem finiteMartin_negative_eq_pickImag {N : ℕ} (D : FiniteGapData N) (y : ℝ) :
    D.finiteMartin (Complex.ofReal (-(y^2)))=(D.finitePickLift ((y:ℂ)*I)).im := by
  have hsq : ((y:ℂ)*I)^2=Complex.ofReal (-(y^2)) := by push_cast; ring_nf; simp
  have hreal : 0≤(Complex.ofReal (-(y^2))).im := by rw [Complex.ofReal_im]
  rw [D.finiteMartin_eq_im hreal,D.finitePickLift_of_re_nonneg (by simp),hsq]

theorem tendsto_infinitePickLift_origin_of_actual_modulus {E : Set ℝ} (hE : IsClosed E)
    {k : ℕ→ℕ} (D : ∀n, FiniteGapData (k n)) {G kappa : ℝ}
    (hG : ∀n, (∑j : Fin (k n), ((D n).right j-(D n).left j))≤G)
    (hsub : ∀n, E⊆(D n).finiteBands) (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀r : ℝ, 0<r → ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (-r) r))
    {F : ℂ→ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finitePickLift) F atTop upperHalfPlaneSet) :
    Tendsto (fun y : ℝ => F ((y:ℂ)*I)) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro epsilon hepsilon
  have hden' : ∀r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (0-r) (0+r)) := by simpa using hden
  obtain ⟨delta,hdelta,hsmall⟩ := exists_uniform_finiteMartin_boundary_modulus hE D hG hsub hk hk1
    hden' (half_pos hepsilon)
  have hsqrt : 0<Real.sqrt delta := Real.sqrt_pos.mpr hdelta
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsqrt)] with y hy hynear
  change 0<y at hy
  change y<Real.sqrt delta at hynear
  have hdist : ‖Complex.ofReal (-(y^2))-(0:ℂ)‖≤delta := by
    simp only [sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_sq]
    have hysq : y^2≤(Real.sqrt delta)^2 := by nlinarith
    simpa only [Real.sq_sqrt hdelta.le] using hysq
  have hnorm : ∀n : ℕ, ‖(D n).finitePickLift ((y:ℂ)*I)‖≤epsilon/2 := by
    intro n
    have hb := (hsmall n (Complex.ofReal (-(y^2))) hdist).le
    rw [finiteMartin_negative_eq_pickImag] at hb
    have him : 0≤((D n).finitePickLift ((y:ℂ)*I)).im :=
      (D n).finitePickLift_im_nonneg (by simpa using hy)
    rwa [norm_eq_im_of_re_zero ((D n).finitePickLift_imaginary_re_zero y) him]
  have hw : (y:ℂ)*I∈upperHalfPlaneSet := by simpa using hy
  have hlimit : ‖F ((y:ℂ)*I)‖≤epsilon/2 :=
    le_of_tendsto (hconv.tendsto_at hw).norm (Eventually.of_forall hnorm)
  simpa only [dist_zero_right] using hlimit.trans_lt (half_lt_self hepsilon)

#print axioms norm_eq_im_of_re_zero
#print axioms finiteMartin_negative_eq_pickImag
#print axioms tendsto_infinitePickLift_origin_of_actual_modulus

end Cantor.InverseSpectral.Realization.Boundary
