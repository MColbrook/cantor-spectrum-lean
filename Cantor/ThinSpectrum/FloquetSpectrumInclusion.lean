module

public import Cantor.ThinSpectrum.ScaledCutoff
public import Cantor.ThinSpectrum.FloquetBounds
public import Cantor.ThinSpectrum.L2Bounds
public import Cantor.ThinSpectrum.ApproximateEigenvectors
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.GCongr

/-!
# A nonzero unit Floquet solution belongs to the genuine whole-line spectrum

Actual compact smooth cutoffs of the canonical classical solution lie in the
actual H² operator domain. Their residuals have a uniform L² bound while their
L² norms tend to infinity by exact positive period mass. The proved resolvent
criterion therefore places the energy in the genuine continuum spectrum.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set MeasureTheory Filter Cantor.Operators
open scoped BoundedContinuousFunction Topology

theorem unit_floquet_solution_mem_spectrum (V : ℝ →ᵇ ℝ) {E T : ℝ} {w : ℝ → ℂ} {rho : ℂ}
    (hw : TauCeti.IsHillSolution (fun x => -V x) (E:ℂ) w) (hT : 0 < T) (hw0 : w≠0)
    (hfloquet : ∀ x, w (x+T)=rho*w x) (hrho : rho.re^2+rho.im^2=1) :
    E ∈ schrodingerSpectrum V := by
  obtain ⟨B,D,hB,hD,hbound⟩ := exists_floquet_global_bounds hw hT hfloquet hrho
  obtain ⟨C,hC,hcutoffbound⟩ := exists_scaledCutoff_derivative_bound
  let K := C*(B+2*D)
  have hK : 0 < K := mul_pos hC (by linarith)
  let R : ℕ → ℝ := fun n => ((n:ℝ)+1)*(T+1)
  have hRone (n : ℕ) : 1 ≤ R n := by dsimp [R]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hR (n : ℕ) : 0 < R n := lt_of_lt_of_le (by norm_num) (hRone n)
  choose u hvalue hresidual using fun n : ℕ =>
    exists_cutoff_domain_vector V hw (scaledCutoff_continuous (R n))
      (scaledCutoffD_continuous (R n)) (scaledCutoffDD_continuous (R n))
      (scaledCutoff_hasCompactSupport (hR n)) (hasDerivAt_scaledCutoff (R n))
      (hasDerivAt_scaledCutoffD (R n))
  let residual : ℕ → L2Space ℝ := fun n => (E:ℂ) • (u n : L2Space ℝ)-schrodinger V (u n)
  have hpoint (n : ℕ) (x : ℝ) :
      ‖scaledCutoffDD (R n) x*w x+2*scaledCutoffD (R n) x*deriv w x‖ ≤ K/R n := by
    have hderivs := hcutoffbound (R n) (hR n) x
    have hratio : C/(R n)^2 ≤ C/R n :=
      div_le_div_of_nonneg_left hC.le (hR n) (by nlinarith [hRone n])
    calc
      _ ≤ ‖scaledCutoffDD (R n) x*w x‖+‖2*scaledCutoffD (R n) x*deriv w x‖ := norm_add_le _ _
      _ = ‖scaledCutoffDD (R n) x‖*‖w x‖+2*‖scaledCutoffD (R n) x‖*‖deriv w x‖ := by simp
      _ ≤ (C/(R n)^2)*B+2*(C/R n)*D := by gcongr <;> first | exact hderivs.1 | exact hderivs.2 | exact (hbound x).1 | exact (hbound x).2
      _ ≤ (C/R n)*B+2*(C/R n)*D := by gcongr
      _ = K/R n := by dsimp [K]; ring
  have hresidual_norm (n : ℕ) : ‖residual n‖ ≤ 2*K := by
    have hsq := l2_norm_sq_le_interval_bound (residual n) (hresidual n)
      (a := -2*R n) (b := 2*R n) (B := K/R n) (by linarith [hRone n])
      (fun x hx => by simp [scaledCutoffD_zero_of_not_mem (hR n) hx,
        scaledCutoffDD_zero_of_not_mem (hR n) hx]) (hpoint n)
    have halgebra : (2*R n-(-2*R n))*(K/R n)^2=4*K^2/R n := by
      field_simp [(hR n).ne']
      ring
    rw [halgebra] at hsq
    have hupper : 4*K^2/R n ≤ (2*K)^2 := by
      apply (div_le_iff₀ (hR n)).mpr
      have hm := mul_le_mul_of_nonneg_left (hRone n) (sq_nonneg (2*K))
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*K)).mp (hsq.trans hupper)
  let mass := ∫ x in 0..T, ‖w x‖^2
  have hmass : 0 < mass := unit_floquet_period_mass_pos hw hT hw0 hfloquet hrho
  have hlower (n : ℕ) : ((n:ℝ)+1)*mass ≤ ‖(u n : L2Space ℝ)‖^2 := by
    have hlength : 0 ≤ ((n:ℝ)+1)*T := mul_nonneg (by positivity) hT.le
    have hlengthR : ((n:ℝ)+1)*T ≤ R n := by dsimp [R]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hineq := interval_integral_norm_sq_le_l2_norm_sq (u n : L2Space ℝ) (hvalue n) hlength
    have hcutIntegral :
        (∫ x in 0..((n:ℝ)+1)*T, ‖scaledCutoff (R n) x*w x‖^2) =
          ∫ x in 0..((n:ℝ)+1)*T, ‖w x‖^2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hxi : x ∈ Icc 0 (((n:ℝ)+1)*T) := by simpa only [uIcc_of_le hlength] using hx
      change ‖scaledCutoff (R n) x*w x‖^2=‖w x‖^2
      rw [scaledCutoff_one (hR n) ⟨hxi.1,hxi.2.trans hlengthR⟩,one_mul]
    rw [hcutIntegral] at hineq
    have hm : (∫ x in 0..((n:ℝ)+1)*T, ‖w x‖^2)=((n:ℝ)+1)*mass := by
      simpa [Nat.cast_add,Nat.cast_one,mass] using floquet_mass_nat_period hw hfloquet hrho (n+1)
    rw [hm] at hineq
    exact hineq
  have hunorm_pos (n : ℕ) : 0 < ‖(u n : L2Space ℝ)‖ := by
    have hpositive : 0 < ((n:ℝ)+1)*mass := mul_pos (by positivity) hmass
    nlinarith [hlower n,norm_nonneg (u n : L2Space ℝ)]
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlinear : Tendsto (fun n : ℕ => ((n:ℝ)+1)*mass) atTop atTop :=
    tendsto_atTop_mono (fun n => by nlinarith [hmass]) (hnat.atTop_mul_const hmass)
  have hsquares : Tendsto (fun n => ‖(u n : L2Space ℝ)‖^2) atTop atTop :=
    tendsto_atTop_mono hlower hlinear
  have hunorm : Tendsto (fun n => ‖(u n : L2Space ℝ)‖) atTop atTop := by
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm] using Real.tendsto_sqrt_atTop.comp hsquares
  have hupper_limit : Tendsto (fun n => (2*K)*‖(u n : L2Space ℝ)‖⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,Pi.inv_apply,Pi.mul_apply] using! tendsto_const_nhds.mul hunorm.inv_tendsto_atTop
  have hrelative : Tendsto (fun n => ‖residual n‖/‖(u n : L2Space ℝ)‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => div_nonneg (norm_nonneg _) (norm_nonneg _)) _ hupper_limit
    intro n
    simpa only [div_eq_mul_inv] using
      div_le_div_of_nonneg_right (hresidual_norm n) (norm_nonneg (u n : L2Space ℝ))
  change (E:ℂ) ∈ complexSpectrum (schrodinger V)
  exact mem_complexSpectrum_of_relative_approximate_eigenvectors u hunorm_pos hrelative

theorem elliptic_energy_mem_spectrum (V : ℝ →ᵇ ℝ) {E T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic (V : ℝ → ℝ) T)
    (helliptic : |(realFundamental V E T) 0 0+(realFundamental V E T) 1 1| < 2) :
    E ∈ schrodingerSpectrum V := by
  obtain ⟨w,hw,hw0,rho,hrho,hfloquet,_⟩ := exists_positive_floquet_solution V.continuous hper helliptic
  have hw' : TauCeti.IsHillSolution (fun x => -V x) (E:ℂ) w := by simpa using! hw
  exact unit_floquet_solution_mem_spectrum V hw' hT hw0 hfloquet hrho

#print axioms unit_floquet_solution_mem_spectrum
#print axioms elliptic_energy_mem_spectrum

end Cantor.ThinSpectrum
