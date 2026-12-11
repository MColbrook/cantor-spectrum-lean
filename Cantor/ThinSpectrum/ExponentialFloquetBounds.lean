module

public import Cantor.ThinSpectrum.FloquetBounds

/-!
# Exponential bounds for actual Floquet solutions

The exponentially rescaled norm is a genuine continuous periodic function.
Compactness of one period supplies a global bound. This handles negative real
multipliers without choosing a matrix logarithm or assuming a dichotomy.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

theorem exists_exponential_bound_of_floquet {w : ℝ → ℂ} {rho : ℂ} {T : ℝ}
    (hwc : Continuous w) (hT : 0 < T) (hrho : rho≠0)
    (hfloquet : ∀ x, w (x+T)=rho*w x) :
    ∃ B : ℝ, 0 < B ∧ ∀ x,
      ‖w x‖ ≤ B*Real.exp ((Real.log ‖rho‖/T)*x) := by
  let c := Real.log ‖rho‖/T
  have hexp : Real.exp (c*T)=‖rho‖ := by
    dsimp [c]
    rw [div_mul_cancel₀ _ hT.ne',Real.exp_log (norm_pos_iff.mpr hrho)]
  have hcancel : ‖rho‖*Real.exp (-(c*T))=1 := by
    rw [← hexp,← Real.exp_add]
    simp
  let f : ℝ → ℝ := fun x => ‖w x‖*Real.exp (-(c*x))
  have hfc : Continuous f := hwc.norm.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
  have hfper : Function.Periodic f T := by
    intro x
    change ‖w (x+T)‖*Real.exp (-(c*(x+T)))=‖w x‖*Real.exp (-(c*x))
    rw [hfloquet,norm_mul,show -(c*(x+T))=-(c*x)+-(c*T) by ring,Real.exp_add]
    calc
      _ = (‖rho‖*Real.exp (-(c*T)))*(‖w x‖*Real.exp (-(c*x))) := by ring
      _ = _ := by rw [hcancel,one_mul]
  obtain ⟨B,hB,hbound⟩ := exists_pos_bound_of_continuous_periodic hfc hfper hT
  refine ⟨B,hB,fun x => ?_⟩
  calc
    ‖w x‖ = f x*Real.exp (c*x) := by
      dsimp [f]
      rw [mul_assoc,← Real.exp_add]
      simp
    _ ≤ B*Real.exp (c*x) := mul_le_mul_of_nonneg_right (hbound x) (Real.exp_nonneg _)

theorem exists_solution_exponential_bounds {V : ℝ → ℝ} {E T : ℝ} {w : ℝ → ℂ} {rho : ℂ}
    (hw : TauCeti.IsHillSolution (fun x => -V x) (E:ℂ) w) (hT : 0 < T) (hrho : rho≠0)
    (hfloquet : ∀ x, w (x+T)=rho*w x) :
    ∃ B : ℝ, 0 < B ∧ ∀ x,
      ‖w x‖ ≤ B*Real.exp ((Real.log ‖rho‖/T)*x) ∧
      ‖deriv w x‖ ≤ B*Real.exp ((Real.log ‖rho‖/T)*x) := by
  obtain ⟨B,hB,hbound⟩ := exists_exponential_bound_of_floquet hw.continuous hT hrho hfloquet
  obtain ⟨D,hD,hdbound⟩ := exists_exponential_bound_of_floquet hw.continuous_deriv hT hrho
    (hill_deriv_floquet hw hfloquet)
  refine ⟨max B D,lt_of_lt_of_le hB (le_max_left _ _),fun x => ⟨?_,?_⟩⟩
  · exact (hbound x).trans (mul_le_mul_of_nonneg_right (le_max_left B D) (Real.exp_nonneg _))
  · exact (hdbound x).trans (mul_le_mul_of_nonneg_right (le_max_right B D) (Real.exp_nonneg _))

theorem exists_reciprocal_floquet_kernel_bounds {V : ℝ → ℝ} {E T : ℝ}
    {u v : ℝ → ℂ} {rho : ℂ}
    (hu : TauCeti.IsHillSolution (fun x => -V x) (E:ℂ) u)
    (hv : TauCeti.IsHillSolution (fun x => -V x) (E:ℂ) v)
    (hT : 0 < T) (hrho : 1 < ‖rho‖)
    (hfu : ∀ x, u (x+T)=rho*u x) (hfv : ∀ x, v (x+T)=rho⁻¹*v x) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ s t : ℝ,
      ‖v t*u s‖ ≤ K*Real.exp (-c*(t-s)) ∧
      ‖deriv v t*u s‖ ≤ K*Real.exp (-c*(t-s)) ∧
      ‖v t*deriv u s‖ ≤ K*Real.exp (-c*(t-s)) := by
  have hne : rho≠0 := by intro h; rw [h,norm_zero] at hrho; linarith
  obtain ⟨B,hB,hbu⟩ := exists_solution_exponential_bounds hu hT hne hfu
  obtain ⟨D,hD,hbv⟩ := exists_solution_exponential_bounds hv hT (inv_ne_zero hne) hfv
  let c := Real.log ‖rho‖/T
  have hc : 0 < c := div_pos (Real.log_pos hrho) hT
  have hinv : Real.log ‖rho⁻¹‖/T = -c := by rw [norm_inv,Real.log_inv]; dsimp [c]; ring
  rw [hinv] at hbv
  have hproduct {a b : ℂ} {s t : ℝ}
      (ha : ‖a‖ ≤ D*Real.exp (-c*t)) (hb : ‖b‖ ≤ B*Real.exp (c*s)) :
      ‖a*b‖ ≤ (B*D)*Real.exp (-c*(t-s)) := by
    rw [norm_mul]
    calc
      _ ≤ (D*Real.exp (-c*t))*(B*Real.exp (c*s)) :=
        mul_le_mul ha hb (norm_nonneg _) (by positivity)
      _ = (B*D)*(Real.exp (-c*t)*Real.exp (c*s)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  refine ⟨B*D,c,mul_pos hB hD,hc,fun s t => ⟨?_,?_,?_⟩⟩
  · exact hproduct (hbv t).1 (hbu s).1
  · exact hproduct (hbv t).2 (hbu s).1
  · exact hproduct (hbv t).1 (hbu s).2

#print axioms exists_exponential_bound_of_floquet
#print axioms exists_solution_exponential_bounds
#print axioms exists_reciprocal_floquet_kernel_bounds

end Cantor.ThinSpectrum
