module

public import Cantor.ThinSpectrum.EnergyShift
public import Cantor.Operators.CompactWindow
public import Cantor.Operators.PeriodicMonodromy
public import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Actual periodic edge sets are locally finite

Both signs of a period-T edge become trace +2 over period 2T. Thus every such
edge lies in the actual compact-resolvent periodic spectrum on the double
circle, which has finitely many spectral values in every bounded window.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set Cantor.Operators IDS
open scoped BoundedContinuousFunction

theorem discriminant_double_period_of_abs_eq_two {V : ℝ → ℝ} (hV : Continuous V)
    {T E : ℝ} (hper : Function.Periodic V T) (hedge : |discriminant V T E|=2) :
    discriminant V (2*T) E=2 := by
  let A := realFundamental V E T
  have hdet : A.det=1 := det_realFundamental hV E T
  have hpow := Matrix.trace_pow_add_two_fin_two A 0
  norm_num [hdet,Matrix.trace_one] at hpow
  have htr : Matrix.trace A=discriminant V T E := matrix2_trace_eq A
  have hsq : (discriminant V T E)^2=4 := by nlinarith [sq_abs (discriminant V T E)]
  have hfund : realFundamental V E (2*T)=A^2 := by
    simpa only [Nat.cast_ofNat] using realFundamental_nat_period hV hper E 2
  change (realFundamental V E (2*T)) 0 0+(realFundamental V E (2*T)) 1 1=2
  rw [← matrix2_trace_eq,hfund,hpow,htr]
  nlinarith

theorem finite_edges_in_Icc (V : ℝ →ᵇ ℝ) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic (V : ℝ → ℝ) T) (a b : ℝ) :
    (Icc a b ∩ {E : ℝ | |discriminant V T E|=2}).Finite := by
  have hper2 : Function.Periodic (V : ℝ → ℝ) (2*T) := by simpa using hper.nat_mul 2
  let : Fact (0 < 2*T) := ⟨by linarith⟩
  let F : C(AddCircle (2*T),ℝ) := ⟨hper2.lift,continuous_coinduced_dom.mpr V.continuous⟩
  have hF : (fun x : ℝ => F x)=(V : ℝ → ℝ) := by
    funext x
    exact hper2.lift_coe x
  have hf := finite_realSpectrum_Icc_of_hasCompactResolvent (periodicSchrodinger (2*T) F)
    (periodicSchrodinger_hasCompactResolvent F) a b
  apply hf.subset
  intro E hE
  refine ⟨hE.1,?_⟩
  change E∈periodicSchrodingerSpectrum (2*T) F
  rw [periodicSchrodingerSpectrum_iff_trace_two]
  change discriminant (fun x : ℝ => F x) (2*T) E=2
  rw [hF]
  exact discriminant_double_period_of_abs_eq_two V.continuous hper hE.2

theorem exists_near_nonedge_energy (V : ℝ →ᵇ ℝ) {T E epsilon : ℝ} (hT : 0 < T)
    (hper : Function.Periodic (V : ℝ → ℝ) T) (hepsilon : 0 < epsilon) :
    ∃ E' : ℝ, dist E' E < epsilon ∧ |discriminant V T E'|≠2 := by
  have hf := finite_edges_in_Icc V hT hper (E-epsilon) (E+epsilon)
  have hi : (Ioo (E-epsilon) (E+epsilon)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨E',hE',hnot⟩ := hi.exists_notMem_finite hf
  refine ⟨E',?_,?_⟩
  · rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hE'.1],by linarith [hE'.2]⟩
  · intro h
    exact hnot ⟨Ioo_subset_Icc_self hE',h⟩

#print axioms discriminant_double_period_of_abs_eq_two
#print axioms finite_edges_in_Icc
#print axioms exists_near_nonedge_energy

end Cantor.ThinSpectrum
