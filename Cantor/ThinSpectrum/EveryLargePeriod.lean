module

public import Cantor.ThinSpectrum.ArbitraryPeriodMeasure
public import Cantor.ThinSpectrum.ArbitraryPeriodBookkeeping
public import Cantor.ThinSpectrum.IdentityGap
public import Cantor.ThinSpectrum.ExponentialAbsorption

/-! # The complete quoted DFL approximation at every sufficiently large period

For every sufficiently large integer N, the actual constructed potential
has period N*T, is uniformly epsilon-close to the original potential, and
has total spectral measure in the energy window at most exp(-sqrt(N*T)).
The blocks use an auxiliary common period; the unused remainder is filled
by the original potential, so there is no divisibility restriction on N.
-/

@[expose] public noncomputable section

namespace Cantor.ThinSpectrum

open Set MeasureTheory Filter Cantor.Operators
open scoped BoundedContinuousFunction Topology

theorem eventually_exponentially_thin_periodic_approximation (V : ℝ→ᵇℝ)
    {T epsilon R : ℝ} (hT : 0<T) (hper : Function.Periodic (V:ℝ→ℝ) T)
    (hepsilon : 0<epsilon) (hR : 0≤R) :
    ∀ᶠ N : ℕ in atTop, 0<N ∧ ∃ U : ℝ→ᵇℝ,
      Function.Periodic (U:ℝ→ℝ) ((N:ℝ)*T) ∧ ‖U-V‖<epsilon ∧
      volume (schrodingerSpectrum U∩Icc (-R) R)≤
        ENNReal.ofReal (Real.exp (-Real.sqrt ((N:ℝ)*T))) := by
  obtain ⟨multiplier,hmultiplier,ell,hell,W,hWper,hclose,hcover⟩ :=
    finite_common_period_resolvent_cover V hT hR (fun E _ =>
      exists_small_superperiod_resolvent_perturbation V (energy:=E) hT hper hepsilon)
  let T0 : ℝ := (multiplier:ℝ)*T
  have hT0 : 0<T0 := mul_pos (by exact_mod_cast hmultiplier) hT
  obtain ⟨c,hc,hconcat⟩ := exists_prescribed_period_measure_concatenations V hell W hT0
    hepsilon hR hWper hclose hcover
  let m : ℕ := 2*ell*multiplier
  have hm : 0<m := by dsimp [m];positivity
  have hmr : (0:ℝ)<m := by exact_mod_cast hm
  let d : ℝ := c/((m:ℝ)*T)
  have hd : 0<d := div_pos hc (mul_pos hmr hT)
  let P := bandMeasurePrefactor V T0 R epsilon
  have hP : 0≤P := (bandMeasurePrefactor_pos V hT0 hR hepsilon).le
  have hseq : Tendsto (fun N : ℕ => (N:ℝ)*T) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hT
  have hAbs := eventually_polynomial_exp_lt_exp_neg_sqrt_sequence
    (P*Real.exp c) 1 hd hseq
  filter_upwards [hAbs,eventually_ge_atTop (4*ell*multiplier),
    hseq.eventually (eventually_ge_atTop (1:ℝ)),eventually_gt_atTop (0:ℕ)]
    with N hAbsN hlarge hL1 hN
  have hfits : blockPeriod ell (N/m) T0≤(N:ℝ)*T := by
    dsimp only [m,T0]
    exact paddedBlock_fits hT hlarge
  obtain ⟨U,hUp,hUn,hvolume⟩ := hconcat (N/m) ((N:ℝ)*T) hL1 (hper.nat_mul N) hfits
  have hquot := quotient_cast_lower (N:=N) hm
  have heq : d*((N:ℝ)*T)=((N:ℝ)/(m:ℝ))*c := by
    dsimp [d]
    field_simp [hT.ne',hmr.ne']
  have hexponent : -(((N/m:ℕ):ℝ))*c≤c-d*((N:ℝ)*T) := by
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_right hquot hc.le]
  have hexp : Real.exp (-(((N/m:ℕ):ℝ))*c)≤Real.exp c*Real.exp (-d*((N:ℝ)*T)) := by
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hbudget : P*((N:ℝ)*T)*Real.exp (-(((N/m:ℕ):ℝ))*c)<
      Real.exp (-Real.sqrt ((N:ℝ)*T)) := by
    calc
      _≤P*((N:ℝ)*T)*(Real.exp c*Real.exp (-d*((N:ℝ)*T))) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg hP (by linarith : 0≤(N:ℝ)*T))
      _=(P*Real.exp c)*((N:ℝ)*T)^(1:ℝ)*Real.exp (-d*((N:ℝ)*T)) := by rw [Real.rpow_one];ring
      _<Real.exp (-Real.sqrt ((N:ℝ)*T)) := hAbsN
  exact ⟨hN,U,hUp,hUn,hvolume.trans (ENNReal.ofReal_le_ofReal hbudget.le)⟩

#print axioms eventually_exponentially_thin_periodic_approximation

end Cantor.ThinSpectrum
