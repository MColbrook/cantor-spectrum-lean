module

public import Cantor.ThinSpectrum.FiniteEdges

/-!
# Every prescribed energy reduces to a genuine scalar double edge

Local finiteness of actual edges lets one first choose a nearby nonedge.
If it is hyperbolic, a small constant shift already removes the prescribed
energy from the actual spectrum. If elliptic, rational phase produces scalar
monodromy at a nearby superperiod edge, moved exactly to the prescribed energy
by a small constant potential shift. No simple-edge perturbation oracle is
used in this reduction.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set Cantor.Operators IDS
open scoped BoundedContinuousFunction

theorem exists_resolvent_or_superperiod_double_edge (V : ℝ →ᵇ ℝ) {T E epsilon : ℝ}
    (hT : 0 < T) (hper : Function.Periodic (V : ℝ → ℝ) T) (hepsilon : 0 < epsilon) :
    ∃ N : ℕ, 0 < N ∧ ∃ W : ℝ →ᵇ ℝ,
      Function.Periodic (W : ℝ → ℝ) ((N:ℝ)*T) ∧ ‖W-V‖ < epsilon ∧
      (E∉schrodingerSpectrum W ∨ ∃ rho : ℝ,
        rho^2=1 ∧ realFundamental W E ((N:ℝ)*T)=rho • (1 : Matrix2)) := by
  have he3 : 0 < epsilon/3 := by positivity
  obtain ⟨E0,hE0,hne⟩ := exists_near_nonedge_energy V (E := E) hT hper he3
  rcases lt_or_gt_of_ne hne with helliptic | hhyper
  · obtain ⟨E1,hE1,N,hN,rho,hrho,hscalar⟩ :=
      exists_near_superperiod_scalar_edge V.continuous hT hper he3 helliptic
    let W := energyShiftPotential V E1 E
    have hdist : dist E1 E < epsilon := by
      have hh := dist_triangle E1 E0 E
      linarith
    have hWp := energyShiftPotential_periodic V (hper.nat_mul N) E1 E
    have hWclose : ‖W-V‖ < epsilon := by rw [energyShiftPotential_norm_sub]; exact hdist
    have hfund := realFundamental_energyShiftPotential V E1 E
      (mul_nonneg (Nat.cast_nonneg N) hT.le)
    exact ⟨N,hN,W,hWp,hWclose,Or.inr ⟨rho,hrho,hfund.trans hscalar⟩⟩
  · let W := energyShiftPotential V E0 E
    have hWp := energyShiftPotential_periodic V hper E0 E
    have hWclose : ‖W-V‖ < epsilon := by rw [energyShiftPotential_norm_sub]; linarith
    have hfund := realFundamental_energyShiftPotential V E0 E hT.le
    have hdisc : discriminant W T E=discriminant V T E0 := congrArg (fun A => A 0 0+A 1 1) hfund
    have hnot : E∉schrodingerSpectrum W := by
      apply hyperbolic_energy_not_mem_spectrum W hT hWp
      change 2 < |discriminant W T E|
      rw [hdisc]
      exact hhyper
    refine ⟨1,by norm_num,W,?_,hWclose,Or.inl hnot⟩
    simpa only [Nat.cast_one,one_mul] using hWp

theorem exists_resolvent_or_superperiod_identity (V : ℝ →ᵇ ℝ) {T E epsilon : ℝ}
    (hT : 0 < T) (hper : Function.Periodic (V : ℝ → ℝ) T) (hepsilon : 0 < epsilon) :
    ∃ N : ℕ, 0 < N ∧ ∃ W : ℝ →ᵇ ℝ,
      Function.Periodic (W : ℝ → ℝ) ((N:ℝ)*T) ∧ ‖W-V‖ < epsilon ∧
      (E∉schrodingerSpectrum W ∨ realFundamental W E ((N:ℝ)*T)=1) := by
  obtain ⟨N,hN,W,hWp,hWclose,hcases⟩ :=
    exists_resolvent_or_superperiod_double_edge V (E := E) hT hper hepsilon
  rcases hcases with hnot | ⟨rho,hrho,hscalar⟩
  · exact ⟨N,hN,W,hWp,hWclose,Or.inl hnot⟩
  · have hperiod : Function.Periodic (W : ℝ → ℝ) (((2*N:ℕ):ℝ)*T) := by
      have hh := hWp.nat_mul 2
      convert hh using 1
      push_cast
      ring
    have hp : realFundamental W E (2*((N:ℝ)*T))=1 := by
      have hh := realFundamental_nat_period W.continuous hWp E 2
      norm_num only [Nat.cast_ofNat] at hh
      rw [hscalar,pow_two,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,
        ← pow_two,hrho,one_smul] at hh
      exact hh
    refine ⟨2*N,by positivity,W,hperiod,hWclose,Or.inr ?_⟩
    have harg : (((2*N:ℕ):ℝ)*T)=2*((N:ℝ)*T) := by push_cast; ring
    rw [harg]
    exact hp

#print axioms exists_resolvent_or_superperiod_double_edge
#print axioms exists_resolvent_or_superperiod_identity

end Cantor.ThinSpectrum
