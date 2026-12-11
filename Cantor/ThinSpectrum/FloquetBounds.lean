module

public import Cantor.ThinSpectrum.ActualConjugacy
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Genuine Floquet solution bounds and positive period mass

A unit-modulus Floquet multiplier makes the norms of both solution and first
derivative periodic. Compactness of one actual period bounds them globally.
Positive Wronskian proves nonzero mass, and the exact periodic integral
identity gives linear growth of the mass over repeated periods.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set MeasureTheory

theorem exists_pos_bound_of_continuous_periodic {f : ℝ → ℝ} {T : ℝ}
    (hfc : Continuous f) (hfper : Function.Periodic f T) (hT : 0 < T) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, f x ≤ B := by
  have hcompact : IsCompact (range f) := by
    rw [← hfper.image_Icc hT 0]
    exact isCompact_Icc.image hfc
  obtain ⟨B,hB⟩ := hcompact.bddAbove
  exact ⟨max B 1,lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    fun x => (hB ⟨x,rfl⟩).trans (le_max_left _ _)⟩

theorem complex_norm_eq_one_of_components {rho : ℂ} (hrho : rho.re^2+rho.im^2=1) : ‖rho‖=1 := by
  have hsq : ‖rho‖^2=1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simpa only [pow_two] using hrho
  nlinarith [norm_nonneg rho]

theorem floquet_norm_periodic {w : ℝ → ℂ} {rho : ℂ} {T : ℝ}
    (hfloquet : ∀ x, w (x+T)=rho*w x) (hrho : rho.re^2+rho.im^2=1) :
    Function.Periodic (fun x => ‖w x‖) T := by
  intro x
  change ‖w (x+T)‖=‖w x‖
  rw [hfloquet,norm_mul,complex_norm_eq_one_of_components hrho,one_mul]

theorem exists_floquet_global_bounds {V : ℝ → ℝ} {E T : ℝ} {w : ℝ → ℂ} {rho : ℂ}
    (hw : TauCeti.IsHillSolution (fun t => -V t) (E:ℂ) w) (hT : 0 < T)
    (hfloquet : ∀ x, w (x+T)=rho*w x) (hrho : rho.re^2+rho.im^2=1) :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ x, ‖w x‖ ≤ B ∧ ‖deriv w x‖ ≤ D := by
  obtain ⟨B,hB,hbound⟩ := exists_pos_bound_of_continuous_periodic hw.continuous.norm
    (floquet_norm_periodic hfloquet hrho) hT
  obtain ⟨D,hD,hdbound⟩ := exists_pos_bound_of_continuous_periodic hw.continuous_deriv.norm
    (floquet_norm_periodic (hill_deriv_floquet hw hfloquet) hrho) hT
  exact ⟨B,D,hB,hD,fun x => ⟨hbound x,hdbound x⟩⟩

theorem RealSchrodingerPair.mass_pos_of_wronskian_pos {V : ℝ → ℝ} {E : ℝ}
    (p : RealSchrodingerPair V E) (hW : 0 < p.wronskian 0) (x : ℝ) : 0 < p.mass x := by
  by_contra hn
  have hzero : p.mass x=0 := le_antisymm (le_of_not_gt hn) (p.mass_nonneg x)
  have husq : (p.u x)^2=0 := by
    dsimp [RealSchrodingerPair.mass] at hzero
    nlinarith [sq_nonneg (p.v x)]
  have hvsq : (p.v x)^2=0 := by
    dsimp [RealSchrodingerPair.mass] at hzero
    nlinarith [sq_nonneg (p.u x)]
  have hu : p.u x=0 := sq_eq_zero_iff.mp husq
  have hv : p.v x=0 := sq_eq_zero_iff.mp hvsq
  have hwx : p.wronskian x=0 := by simp [RealSchrodingerPair.wronskian,hu,hv]
  rw [p.wronskian_eq] at hwx
  exact hW.ne' hwx

theorem floquet_period_mass_pos {V : ℝ → ℝ} {E T : ℝ} {w : ℝ → ℂ}
    (hw : TauCeti.IsHillSolution (fun t => -V t) (E:ℂ) w) (hT : 0 < T)
    (hW : 0 < (hillSolutionPair hw).wronskian 0) :
    0 < ∫ x in 0..T, ‖w x‖^2 := by
  apply intervalIntegral.integral_pos hT (hw.continuous.norm.pow 2).continuousOn
    (fun _ _ => sq_nonneg _)
  refine ⟨0,⟨le_rfl,hT.le⟩,?_⟩
  simpa only [hillSolutionPair_mass,Pi.pow_apply] using!
    (hillSolutionPair hw).mass_pos_of_wronskian_pos hW 0

theorem unit_floquet_period_mass_pos {V : ℝ → ℝ} {E T : ℝ} {w : ℝ → ℂ} {rho : ℂ}
    (hw : TauCeti.IsHillSolution (fun t => -V t) (E:ℂ) w) (hT : 0 < T) (hw0 : w≠0)
    (hfloquet : ∀ x, w (x+T)=rho*w x) (hrho : rho.re^2+rho.im^2=1) :
    0 < ∫ x in 0..T, ‖w x‖^2 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hw0
  simp only [Pi.zero_apply] at hx
  obtain ⟨y,hy,hxy⟩ := (floquet_norm_periodic hfloquet hrho).exists_mem_Ico₀ hT x
  apply intervalIntegral.integral_pos hT (hw.continuous.norm.pow 2).continuousOn
    (fun _ _ => sq_nonneg _)
  refine ⟨y,⟨hy.1,hy.2.le⟩,?_⟩
  change 0 < ‖w y‖^2
  rw [← hxy]
  exact sq_pos_of_pos (norm_pos_iff.mpr hx)

theorem floquet_mass_nat_period {V : ℝ → ℝ} {E T : ℝ} {w : ℝ → ℂ} {rho : ℂ}
    (hw : TauCeti.IsHillSolution (fun t => -V t) (E:ℂ) w)
    (hfloquet : ∀ x, w (x+T)=rho*w x) (hrho : rho.re^2+rho.im^2=1) (n : ℕ) :
    (∫ x in 0..(n:ℝ)*T, ‖w x‖^2)=(n:ℝ)*(∫ x in 0..T, ‖w x‖^2) := by
  have hper : Function.Periodic (fun x => ‖w x‖^2) T :=
    fun x => congrArg (fun r : ℝ => r^2) (floquet_norm_periodic hfloquet hrho x)
  simpa [zsmul_eq_mul,smul_eq_mul] using hper.intervalIntegral_add_zsmul_eq (n:ℤ) 0
    (fun a b => (hw.continuous.norm.pow 2).intervalIntegrable a b)

#print axioms exists_floquet_global_bounds
#print axioms floquet_period_mass_pos
#print axioms unit_floquet_period_mass_pos
#print axioms floquet_mass_nat_period

end Cantor.ThinSpectrum
