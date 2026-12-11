module

public import Cantor.ThinSpectrum.TransferLocality
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Actual transfer growth on long unchanged periodic blocks

Period monodromies at all base points have the same actual trace. Interval
locality therefore transfers the uniform real-power growth to every position
in a complete cell of a long periodic block inside another potential.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set

theorem matrix2_trace_eq (A : Matrix2) : Matrix.trace A=A 0 0+A 1 1 := by
  simp [Matrix.trace,Fin.sum_univ_two]

theorem realTransfer_period_trace {V : ℝ → ℝ} (hV : Continuous V) {T : ℝ}
    (hper : Function.Periodic V T) (E s : ℝ) :
    Matrix.trace (realTransfer V E (s+T) s)=Matrix.trace (realFundamental V E T) := by
  have hdet : IsUnit (realFundamental V E s).det := by
    rw [det_realFundamental hV]
    exact isUnit_one
  rw [realTransfer,realFundamental_add_period hV hper,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hdet,one_mul]

theorem realFundamental_shift_period_trace {V : ℝ → ℝ} (hV : Continuous V) {T : ℝ}
    (hper : Function.Periodic V T) (E s : ℝ) :
    Matrix.trace (realFundamental (fun x => V (x+s)) E T)=
      Matrix.trace (realFundamental V E T) := by
  have ht : realTransfer V E (s+T) s=realFundamental (fun x => V (x+s)) E T := by
    simpa only [add_sub_cancel_left] using! realTransfer_eq_shifted_fundamental hV E (s+T) s
  rw [← ht]
  exact realTransfer_period_trace hV hper E s

theorem periodic_transfer_power_growth_at_base {V : ℝ → ℝ} (hV : Continuous V) {T : ℝ}
    (hper : Function.Periodic V T) {E eta : ℝ} (heta : 2 < eta)
    (htrace : eta ≤ |(realFundamental V E T) 0 0+(realFundamental V E T) 1 1|)
    (s : ℝ) (n : ℕ) :
    Real.exp ((n:ℝ)*Real.log (eta/2)) ≤
      hsNorm (realTransfer V E (s+(n:ℝ)*T) s) := by
  let W := fun x => V (x+s)
  have hW : Continuous W := hV.comp (continuous_id.add continuous_const)
  have hWp : Function.Periodic W T := by
    intro x
    simpa only [W,add_assoc,add_comm,add_left_comm] using hper (x+s)
  have htr : eta ≤ |(realFundamental W E T) 0 0+(realFundamental W E T) 1 1| := by
    change eta ≤ |(realFundamental (fun x => V (x+s)) E T) 0 0+
      (realFundamental (fun x => V (x+s)) E T) 1 1|
    rw [← matrix2_trace_eq,realFundamental_shift_period_trace hV hper,matrix2_trace_eq]
    exact htrace
  rw [realTransfer_eq_shifted_fundamental hV,
    show s+(n:ℝ)*T-s=(n:ℝ)*T by ring]
  change Real.exp _ ≤ hsNorm (realFundamental W E ((n:ℝ)*T))
  rw [realFundamental_nat_period hW hWp]
  exact transfer_power_growth_of_trace_lower (det_realFundamental hW E T) heta htr n

theorem transfer_growth_on_periodic_block {U W : ℝ → ℝ}
    (hU : Continuous U) (hW : Continuous W) {T : ℝ} (hT : 0 ≤ T)
    (hper : Function.Periodic W T) {E eta base : ℝ} (heta : 2 < eta)
    (htrace : eta ≤ |(realFundamental W E T) 0 0+(realFundamental W E T) 1 1|)
    (n : ℕ) (heq : EqOn U W (Icc base (base+((n:ℝ)+1)*T)))
    {r : ℝ} (hr : r∈Icc 0 T) :
    Real.exp ((n:ℝ)*Real.log (eta/2)) ≤
      hsNorm (realTransfer U E (base+r+(n:ℝ)*T) (base+r)) := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hst : base+r ≤ base+r+(n:ℝ)*T := by nlinarith
  have hsub : Icc (base+r) (base+r+(n:ℝ)*T)⊆Icc base (base+((n:ℝ)+1)*T) := by
    intro x hx
    constructor <;> nlinarith [hr.1,hr.2,hx.1,hx.2]
  rw [realTransfer_eq_of_potential_eqOn hU hW E hst (heq.mono hsub)]
  exact periodic_transfer_power_growth_at_base hW hper heta htrace (base+r) n

theorem conjugacy_sum_sq_lower_of_transfer_growth {V : ℝ → ℝ} {E : ℝ} {w : ℝ → ℂ}
    (hV : Continuous V) (hw : TauCeti.IsHillSolution (fun x => -V x) (E:ℂ) w)
    (hW : 0 < (hillSolutionPair hw).wronskian 0) {s t L : ℝ}
    (hgrowth : L ≤ hsNorm (realTransfer V E t s)) :
    2*L ≤ hsNorm ((hillSolutionPair hw).conjugacy t)^2+
      hsNorm ((hillSolutionPair hw).conjugacy s)^2 := by
  let p := hillSolutionPair hw
  have h := hsNorm_mul_le (p.conjugacy t)⁻¹ (p.conjugacy s)
  rw [hsNorm_inv (p.det_conjugacy hW t)] at h
  rw [realTransfer_eq_floquet_conjugacy hV hw hW] at hgrowth
  have hp := hgrowth.trans h
  nlinarith [sq_nonneg (hsNorm (p.conjugacy t)-hsNorm (p.conjugacy s))]

#print axioms realTransfer_period_trace
#print axioms periodic_transfer_power_growth_at_base
#print axioms transfer_growth_on_periodic_block
#print axioms conjugacy_sum_sq_lower_of_transfer_growth

end Cantor.ThinSpectrum
