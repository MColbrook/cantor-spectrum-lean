module

public import Cantor.ThinSpectrum.BandCount.EigenCount
public import Cantor.ThinSpectrum.IDS.TraceVariation
public import Cantor.Operators.PeriodicMonodromy

/-! # Actual band edges are actual double-period spectral values

Both signs of the one-period edge condition become trace +2 after doubling
the physical period. Thus one genuine periodic operator controls all edges,
and the proved Fourier spectral count applies uniformly.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum.BandCount

open TauCeti CircleSobolev Cantor.Operators Set IDS
open scoped BoundedContinuousFunction

def circlePotential {T : ℝ} (V : ℝ →ᵇ ℝ) (hper : Function.Periodic (V:ℝ→ℝ) T) :
    C(AddCircle T, ℝ) where
  toFun := hper.lift
  continuous_toFun := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    convert V.continuous using 1
    exact funext fun x => hper.lift_coe x

@[simp] theorem circlePotential_coe {T : ℝ} (V : ℝ →ᵇ ℝ)
    (hper : Function.Periodic (V:ℝ→ℝ) T) (x : ℝ) :
    circlePotential V hper (x : AddCircle T)=V x := rfl

theorem circlePotential_norm_le {T : ℝ} [Fact (0 < T)] (V : ℝ →ᵇ ℝ)
    (hper : Function.Periodic (V:ℝ→ℝ) T) : ‖circlePotential V hper‖ ≤ ‖V‖ := by
  apply (ContinuousMap.norm_le (circlePotential V hper) (norm_nonneg V)).mpr
  intro x
  refine QuotientAddGroup.induction_on x (fun y => ?_)
  exact V.norm_coe_le_norm y

theorem matrix_trace_square_of_abs_trace_two (M : Matrix2) (hdet : M.det=1)
    (htrace : |M 0 0+M 1 1|=2) : (M*M) 0 0+(M*M) 1 1=2 := by
  have hsq := congrArg (fun x : ℝ => x^2) htrace
  rw [sq_abs] at hsq
  simp only [Matrix.det_fin_two] at hdet
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  nlinarith

theorem edge_mem_double_period_spectrum {T : ℝ} (hT : 0 < T) (V : ℝ →ᵇ ℝ)
    (hper : Function.Periodic (V:ℝ→ℝ) T) (E : ℝ)
    (hedge : |discriminant V T E|=2) :
    letI : Fact (0 < 2*T) := ⟨by linarith⟩
    let hper2 : Function.Periodic (V:ℝ→ℝ) (2*T) := by
      simpa only [two_nsmul,two_mul] using hper.nsmul 2
    E∈(periodicSchrodinger (2*T) (circlePotential V hper2)).realSpectrum := by
  dsimp only
  letI : Fact (0 < 2*T) := ⟨by linarith⟩
  have hper2 : Function.Periodic (V:ℝ→ℝ) (2*T) := by
    simpa only [two_nsmul,two_mul] using hper.nsmul 2
  have hfun : (fun x : ℝ => circlePotential V hper2 (x : AddCircle (2*T)))=V := by
    funext x
    exact circlePotential_coe V hper2 x
  change E∈periodicSchrodingerSpectrum (2*T) (circlePotential V hper2)
  rw [periodicSchrodingerSpectrum_iff_trace_two,hfun]
  have hpower := realFundamental_nat_period V.continuous hper E 2
  norm_num only [Nat.cast_ofNat,pow_two] at hpower
  rw [hpower]
  exact matrix_trace_square_of_abs_trace_two _ (det_realFundamental V.continuous E T) hedge

#print axioms circlePotential_norm_le
#print axioms edge_mem_double_period_spectrum

end Cantor.ThinSpectrum.BandCount
