module

public import Cantor.InverseSpectral.Comb.TransitionExpansion
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The actual linear coefficient of a normalized Pick map

The canonical finite Nevanlinna measure need not have compact support.
Its normalized imaginary kernel is bounded by one on the integer-height
ray and tends pointwise to zero. Genuine dominated convergence therefore
identifies the linear coefficient. A coefficient-one asymptotic forces
the actual inequality `Im F(z) >= Im z`, without a measure or growth
coefficient assumption in the final theorem.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Bornology Complex Filter MeasureTheory Set TauCeti UpperHalfPlane
open scoped Topology

def pickIntegerRay (n : ℕ) : ℂ := Complex.ofReal ((n:ℝ)+1)*I

theorem tendsto_pickIntegerRay :
    Tendsto pickIntegerRay atTop (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) := by
  apply tendsto_inf.mpr
  constructor
  · rw [← tendsto_norm_atTop_iff_cobounded]
    have heq : (fun n => ‖pickIntegerRay n‖) = fun n : ℕ => (n:ℝ)+1 := by
      funext n
      simp only [pickIntegerRay,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < (n:ℝ)+1),Complex.norm_I,mul_one]
    rw [heq]
    exact tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ (n:ℝ)+1 by linarith)
      tendsto_natCast_atTop_atTop
  · apply tendsto_principal.mpr
    exact Eventually.of_forall (fun n => by change 0 < (pickIntegerRay n).im; simp [pickIntegerRay]; positivity)

theorem tendsto_nevanlinna_normalized_imaginary {F : ℂ → ℂ} {rho : Measure ℝ}
    [IsFiniteMeasure rho] {alpha beta : ℝ}
    (hrep : ∀ z ∈ upperHalfPlaneSet,
      F z = (beta:ℂ)*z+∫ t, nevanlinnaKernel z t ∂rho+(alpha:ℂ)) :
    Tendsto (fun n : ℕ => (F (pickIntegerRay n)).im/((n:ℝ)+1)) atTop (𝓝 beta) := by
  let q : ℕ → ℝ → ℝ := fun n t => (1+t^2)/(t^2+((n:ℝ)+1)^2)
  have hq0 (n : ℕ) (t : ℝ) : 0 ≤ q n t := by dsimp [q]; positivity
  have hq1 (n : ℕ) (t : ℝ) : q n t ≤ 1 := by
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    dsimp [q]
    apply (div_le_one (by positivity : 0 < t^2+((n:ℝ)+1)^2)).mpr
    nlinarith
  have hpoint (t : ℝ) : Tendsto (fun n => q n t) atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ => t^2+((n:ℝ)+1)^2) atTop atTop := by
      apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
      intro n
      have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
      nlinarith [sq_nonneg t]
    simpa only [q,div_eq_mul_inv,mul_zero,Function.comp_def] using!
      (tendsto_inv_atTop_zero.comp hden).const_mul (1+t^2)
  have hlim := tendsto_integral_of_dominated_convergence (μ:=rho) (fun _ : ℝ => (1:ℝ))
    (F:=q) (f:=fun _ => (0:ℝ))
    (fun n => (by fun_prop : Measurable (q n)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hq0 n t)]
      exact hq1 n t)) (Eventually.of_forall hpoint)
  have hlimq : Tendsto (fun n => beta+∫ t, q n t ∂rho) atTop (𝓝 beta) := by
    simpa only [integral_zero,add_zero] using hlim.const_add beta
  apply hlimq.congr
  intro n
  let y : ℝ := (n:ℝ)+1
  have hy : 0 < y := by dsimp [y]; positivity
  have hz : pickIntegerRay n ∈ upperHalfPlaneSet := by change 0 < (pickIntegerRay n).im; simpa [pickIntegerRay] using hy
  have hint := integrable_nevanlinnaKernel hz rho
  have him : (F (pickIntegerRay n)).im = beta*y + ∫ t, (nevanlinnaKernel (pickIntegerRay n) t).im ∂rho := by
    have hswap : (∫ t, nevanlinnaKernel (pickIntegerRay n) t ∂rho).im =
        ∫ t, (nevanlinnaKernel (pickIntegerRay n) t).im ∂rho := by
      simpa only [Complex.imCLM_apply,Function.comp_def] using!
        (Complex.imCLM.integral_comp_comm hint).symm
    rw [hrep _ hz]
    simp only [Complex.add_im,Complex.ofReal_im,add_zero]
    rw [hswap]
    simp [pickIntegerRay,y,Complex.mul_im]
  have hqintegral : (∫ t, q n t ∂rho) = (1/y)*(∫ t, (nevanlinnaKernel (pickIntegerRay n) t).im ∂rho) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    change q n t = (1/y)*(nevanlinnaKernel (pickIntegerRay n) t).im
    rw [nevanlinnaKernel_im]
    have hn : normSq ((t:ℂ)-pickIntegerRay n) = t^2+y^2 := by
      simp [pickIntegerRay,y,Complex.normSq_apply]
      ring
    rw [hn]
    simp only [pickIntegerRay,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_mul,add_zero]
    change (1+t^2)/(t^2+y^2) = (1/y)*(y*(1+t^2)/(t^2+y^2))
    field_simp
  rw [hqintegral,him]
  change beta+(1/y)*(∫ t, (nevanlinnaKernel (pickIntegerRay n) t).im ∂rho) =
    (beta*y+∫ t, (nevanlinnaKernel (pickIntegerRay n) t).im ∂rho)/y
  field_simp <;> ring

theorem pick_im_ge_im_of_ray_normalization {F : ℂ → ℂ}
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hPick : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (F z).im)
    (hnorm : Tendsto (fun n => F (pickIntegerRay n)/pickIntegerRay n) atTop (𝓝 1)) :
    ∀ z ∈ upperHalfPlaneSet, z.im ≤ (F z).im := by
  obtain ⟨rho,beta,hrho,hbeta,hrep⟩ := exists_isFiniteMeasure_eq_nevanlinnaKernel_add hFd hPick
  letI : IsFiniteMeasure rho := hrho
  have hlim := tendsto_nevanlinna_normalized_imaginary hrep
  have hone : Tendsto (fun n : ℕ => (F (pickIntegerRay n)).im/((n:ℝ)+1)) atTop (𝓝 1) := by
    have hre := (Complex.continuous_re.tendsto (1:ℂ)).comp hnorm
    apply hre.congr
    intro n
    have hn : 0 < (n:ℝ)+1 := by positivity
    simp [pickIntegerRay,Complex.div_re,Complex.normSq_apply]
    field_simp [hn.ne'] <;> ring
  have hb : beta = 1 := tendsto_nhds_unique hlim hone
  intro z hz
  simpa only [hb,one_mul] using nevanlinna_im_ge_linear hrep hz

theorem pick_im_ge_im_of_normalization {F : ℂ → ℂ}
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hPick : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (F z).im)
    (hnorm : Tendsto (fun z => F z/z)
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1)) :
    ∀ z ∈ upperHalfPlaneSet, z.im ≤ (F z).im :=
  pick_im_ge_im_of_ray_normalization hFd hPick (hnorm.comp tendsto_pickIntegerRay)

#print axioms tendsto_pickIntegerRay
#print axioms tendsto_nevanlinna_normalized_imaginary
#print axioms pick_im_ge_im_of_ray_normalization
#print axioms pick_im_ge_im_of_normalization

end Cantor.InverseSpectral.Comb
