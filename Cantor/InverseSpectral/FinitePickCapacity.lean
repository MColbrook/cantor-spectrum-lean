module

public import Cantor.InverseSpectral.FinitePickMeasure
public import Cantor.InverseSpectral.PickRayResolvent

/-! # The finite Pick measure has the exact physical first-moment mass

The linear coefficient and total mass are identified by two actual
derivative limits: the constructed critical differential and the
dominated-convergence resolvent integral. No growth coefficient or measure
mass is inserted as an assumption.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral

open Bornology Complex Filter Set TauCeti MeasureTheory UpperHalfPlane
open scoped Topology BigOperators

theorem tendsto_zero_of_sq_pickRay_mul {f : ℕ → ℂ} {L : ℂ}
    (h : Tendsto (fun n => (pickAsymptoticRay n)^2*f n) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 0) := by
  have hi := tendsto_inv₀_cobounded.comp (tendsto_sq_pickAsymptoticRay.mono_right inf_le_left)
  have hlim : Tendsto (fun n => ((pickAsymptoticRay n)^2*f n)*((pickAsymptoticRay n)^2)⁻¹)
      atTop (𝓝 0) := by simpa using h.mul hi
  apply hlim.congr
  intro n
  have hw : pickAsymptoticRay n≠0 := by
    intro heq
    have := pickAsymptoticRay_im_pos n
    simp [heq] at this
  field_simp [hw]

namespace Realization.FiniteGapData

variable {N : ℕ} (D : FiniteGapData N)

theorem finitePickLift_deriv_of_representation {mu : Measure ℝ} [IsFiniteMeasure mu]
    {alpha beta : ℝ}
    (hrep : ∀z∈upperHalfPlaneSet,
      D.finitePickLift z=(alpha:ℂ)+(beta:ℂ)*z+resolventTransform mu z)
    {z : ℂ} (hz : 0<z.im) :
    deriv D.finitePickLift z=(beta:ℂ)+deriv (resolventTransform mu) z := by
  have hr := hasDerivAt_resolventTransform_of_im_ne_zero (μ:=mu) hz.ne'
  have hlin : HasDerivAt (fun w : ℂ => (alpha:ℂ)+(beta:ℂ)*w) (beta:ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (beta:ℂ)).const_add (alpha:ℂ)
  have heq : D.finitePickLift =ᶠ[𝓝 z]
      (fun w => (alpha:ℂ)+(beta:ℂ)*w+resolventTransform mu w) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    exact hrep w hw
  simpa only [hr.deriv] using ((hlin.add hr).congr_of_eventuallyEq heq).deriv

theorem finitePickLift_coefficients_of_representation {mu : Measure ℝ} [IsFiniteMeasure mu]
    {alpha beta : ℝ}
    (hrep : ∀z∈upperHalfPlaneSet,
      D.finitePickLift z=(alpha:ℂ)+(beta:ℂ)*z+resolventTransform mu z) :
    beta=1 ∧ mu.real univ= -D.criticalFirstMoment := by
  have hmuScaled := tendsto_sq_pickRay_mul_deriv_resolventTransform mu
  have hmu := tendsto_zero_of_sq_pickRay_mul hmuScaled
  have hF := tendsto_zero_of_sq_pickRay_mul D.tendsto_finitePickLift_derivative_first_correction
  have hFone : Tendsto (fun n => deriv D.finitePickLift (pickAsymptoticRay n)) atTop (𝓝 (1:ℂ)) := by
    simpa using hF.add_const 1
  have hFbeta : Tendsto (fun n => deriv D.finitePickLift (pickAsymptoticRay n)) atTop (𝓝 (beta:ℂ)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hmu).congr
      (fun n => (D.finitePickLift_deriv_of_representation hrep (pickAsymptoticRay_im_pos n)).symm)
  have hbeta : beta=1 := by exact_mod_cast tendsto_nhds_unique hFbeta hFone
  refine ⟨hbeta,?_⟩
  have hFScaled : Tendsto (fun n => (pickAsymptoticRay n)^2*
      deriv (resolventTransform mu) (pickAsymptoticRay n)) atTop (𝓝 (-(D.criticalFirstMoment:ℂ))) := by
    apply D.tendsto_finitePickLift_derivative_first_correction.congr
    intro n
    rw [D.finitePickLift_deriv_of_representation hrep (pickAsymptoticRay_im_pos n),hbeta]
    simp
  exact_mod_cast tendsto_nhds_unique hmuScaled hFScaled

theorem exists_finitePickLift_capacity_representation :
    ∃ (mu : Measure ℝ) (alpha : ℝ), IsFiniteMeasure mu ∧
      mu.real univ= -D.criticalFirstMoment ∧
      mu.real univ≤(∑j : Fin N, (D.right j-D.left j))/2 ∧
      (∀z∈upperHalfPlaneSet, D.finitePickLift z=(alpha:ℂ)+z+resolventTransform mu z) := by
  obtain ⟨mu,alpha,beta,hfinite,hbeta,hnull,hrep⟩ := D.exists_finitePickLift_resolvent_representation
  letI : IsFiniteMeasure mu := hfinite
  obtain ⟨hb,hmass⟩ := D.finitePickLift_coefficients_of_representation hrep
  refine ⟨mu,alpha,hfinite,hmass,?_,?_⟩
  · rw [hmass]
    exact (neg_le_abs _).trans D.abs_criticalFirstMoment_le
  · simpa only [hb,Complex.ofReal_one,one_mul] using hrep

#print axioms finitePickLift_deriv_of_representation
#print axioms finitePickLift_coefficients_of_representation
#print axioms exists_finitePickLift_capacity_representation

end Realization.FiniteGapData

#print axioms tendsto_zero_of_sq_pickRay_mul

end Cantor.InverseSpectral
