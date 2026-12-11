module

public import Cantor.ThinSpectrum.RationalPhase

/-!
# Actual constant-energy shifts and small double-edge potentials

Adding a constant to the potential and the energy leaves the actual ODE
coefficient unchanged. This moves a nearby rational-phase double edge to the
prescribed energy, with exactly the same small uniform perturbation bound.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set TauCeti IDS
open scoped BoundedContinuousFunction

theorem firstOrderFlow_add_constant {V : ℝ → ℝ} (hV : Continuous V) (E c : ℝ)
    {L : ℝ} (hL : 0 ≤ L) (v : PhaseSpace) :
    firstOrderFlow (fun x => V x+c) (E+c) L v=firstOrderFlow V E L v := by
  let W := fun x => V x+c
  have hW : Continuous W := hV.add continuous_const
  have hM := continuous_coefficient_time hW (E+c)
  have hN := continuous_coefficient_time hV E
  have hdW (t : ℝ) := hasDerivAt_dysonSeriesLeft_apply hM v t
  have hdV (t : ℝ) := hasDerivAt_dysonSeriesLeft_apply hN v t
  have hc (t : ℝ) : coefficient W (E+c) t=coefficient V E t := by
    apply ContinuousLinearMap.ext
    intro z
    rw [coefficient_apply,coefficient_apply]
    apply Prod.ext
    · rfl
    · dsimp only [W]
      ring
  have heq : EqOn (fun t => firstOrderFlow W (E+c) t v)
      (fun t => firstOrderFlow V E t v) (Icc 0 L) := by
    apply linearODE_eqOn_Icc hM
      (continuous_iff_continuousAt.mpr fun t => (hdW t).continuousAt)
      (continuous_iff_continuousAt.mpr fun t => (hdV t).continuousAt)
      (fun t _ => hdW t)
    · intro t _
      rw [hc]
      exact hdV t
    · simp
  exact heq ⟨hL,le_rfl⟩

theorem realFundamental_add_constant {V : ℝ → ℝ} (hV : Continuous V) (E c : ℝ)
    {L : ℝ} (hL : 0 ≤ L) :
    realFundamental (fun x => V x+c) (E+c) L=realFundamental V E L := by
  have hW : Continuous (fun x => V x+c) := hV.add continuous_const
  have h1 := firstOrderFlow_add_constant hV E c hL (1,0)
  have h2 := firstOrderFlow_add_constant hV E c hL (0,1)
  rw [firstOrderFlow_apply hW,firstOrderFlow_apply hV] at h1 h2
  simp only [mul_one,mul_zero,add_zero,zero_add] at h1 h2
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrArg Prod.fst h1
  · exact congrArg Prod.fst h2
  · exact congrArg Prod.snd h1
  · exact congrArg Prod.snd h2

def energyShiftPotential (V : ℝ →ᵇ ℝ) (source target : ℝ) : ℝ →ᵇ ℝ :=
  V+BoundedContinuousFunction.const ℝ (target-source)

theorem energyShiftPotential_norm_sub (V : ℝ →ᵇ ℝ) (source target : ℝ) :
    ‖energyShiftPotential V source target-V‖=dist source target := by
  have heq : energyShiftPotential V source target-V=
      BoundedContinuousFunction.const ℝ (target-source) := by unfold energyShiftPotential; abel
  rw [heq,BoundedContinuousFunction.norm_const_eq,Real.norm_eq_abs,Real.dist_eq,abs_sub_comm]

theorem energyShiftPotential_periodic (V : ℝ →ᵇ ℝ) {T : ℝ}
    (hper : Function.Periodic (V : ℝ → ℝ) T) (source target : ℝ) :
    Function.Periodic (energyShiftPotential V source target : ℝ → ℝ) T := by
  intro x
  change V (x+T)+(target-source)=V x+(target-source)
  rw [hper x]

theorem realFundamental_energyShiftPotential (V : ℝ →ᵇ ℝ) (source target : ℝ)
    {L : ℝ} (hL : 0 ≤ L) :
    realFundamental (energyShiftPotential V source target) target L=realFundamental V source L := by
  change realFundamental (fun x => V x+(target-source)) target L=_
  have hh := realFundamental_add_constant V.continuous source (target-source) hL
  rw [show source+(target-source)=target by ring] at hh
  exact hh

theorem exists_small_superperiod_double_edge (V : ℝ →ᵇ ℝ) {T E epsilon : ℝ}
    (hT : 0 < T) (hper : Function.Periodic (V : ℝ → ℝ) T) (hepsilon : 0 < epsilon)
    (helliptic : |discriminant V T E|<2) :
    ∃ N : ℕ, 0 < N ∧ ∃ W : ℝ →ᵇ ℝ,
      Function.Periodic (W : ℝ → ℝ) ((N:ℝ)*T) ∧ ‖W-V‖ < epsilon ∧
      ∃ rho : ℝ, rho^2=1 ∧ realFundamental W E ((N:ℝ)*T)=rho • (1 : Matrix2) := by
  obtain ⟨E',hE',N,hN,rho,hrho,hscalar⟩ :=
    exists_near_superperiod_scalar_edge V.continuous hT hper hepsilon helliptic
  let W : ℝ →ᵇ ℝ := V+BoundedContinuousFunction.const ℝ (E-E')
  have hperN : Function.Periodic (V : ℝ → ℝ) ((N:ℝ)*T) := hper.nat_mul N
  have hWp : Function.Periodic (W : ℝ → ℝ) ((N:ℝ)*T) := by
    intro x
    change V (x+(N:ℝ)*T)+(E-E')=V x+(E-E')
    rw [hperN x]
  have hWclose : ‖W-V‖ < epsilon := by
    have heq : W-V=BoundedContinuousFunction.const ℝ (E-E') := by dsimp only [W]; abel
    rw [heq,BoundedContinuousFunction.norm_const_eq,Real.norm_eq_abs,abs_sub_comm]
    simpa only [Real.dist_eq] using hE'
  have hfund : realFundamental W E ((N:ℝ)*T)=realFundamental V E' ((N:ℝ)*T) := by
    change realFundamental (fun x => V x+(E-E')) E ((N:ℝ)*T)=_
    have hh := realFundamental_add_constant V.continuous E' (E-E')
      (mul_nonneg (Nat.cast_nonneg N) hT.le)
    rw [show E'+(E-E')=E by ring] at hh
    exact hh
  exact ⟨N,hN,W,hWp,hWclose,rho,hrho,hfund.trans hscalar⟩

#print axioms firstOrderFlow_add_constant
#print axioms realFundamental_add_constant
#print axioms energyShiftPotential_norm_sub
#print axioms realFundamental_energyShiftPotential
#print axioms exists_small_superperiod_double_edge

end Cantor.ThinSpectrum
