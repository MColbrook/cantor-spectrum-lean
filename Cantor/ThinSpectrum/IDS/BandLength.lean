module

public import Cantor.ThinSpectrum.IDS.Estimate
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Band length from the actual phase density

A real mean-value theorem bounds an interval by its phase variation. Since
arccos takes values in [0,pi], a uniform phase-density lower bound c gives
the exact length upper bound 1/(T c). No global IDS identification is used.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum.IDS

open Set

theorem interval_length_le_of_abs_deriv_lower {f : ℝ → ℝ} {a b L c : ℝ}
    (hab : a < b) (hc : 0 < c) (hf : ContinuousOn f (Icc a b))
    (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hbound : ∀ x∈Ioo a b, c ≤ |deriv f x|) (hvariation : |f b-f a| ≤ L) :
    b-a ≤ L/c := by
  obtain ⟨x,hx,hslope⟩ := exists_deriv_eq_slope f hab hf hfd
  have h := hbound x hx
  rw [hslope,abs_div,abs_of_pos (sub_pos.mpr hab)] at h
  have hprod := (le_div_iff₀ (sub_pos.mpr hab)).mp h
  exact (le_div_iff₀ hc).mpr (by nlinarith)

theorem continuous_floquetPhase {V : ℝ → ℝ} (hV : Continuous V) (T : ℝ) :
    Continuous (floquetPhase V T) := by
  change Continuous (fun e => Real.arccos (discriminant V T e/2))
  exact Real.continuous_arccos.comp ((continuous_realFundamental_trace hV T).div_const 2)

theorem differentiableAt_floquetPhase {V : ℝ → ℝ} (hV : Continuous V) (T E : ℝ)
    (helliptic : |discriminant V T E| < 2) :
    DifferentiableAt ℝ (floquetPhase V T) E := by
  have hb := abs_lt.mp helliptic
  have h1 : discriminant V T E/2 ≠ -1 := by linarith
  have h2 : discriminant V T E/2 ≠ 1 := by linarith
  have h := ((Real.hasDerivAt_arccos h1 h2).comp E
    ((hasDerivAt_discriminant hV E T).div_const 2)).differentiableAt
  change DifferentiableAt ℝ (fun e => Real.arccos (discriminant V T e/2)) E
  simpa only [Function.comp_def] using h

theorem band_length_le_of_phaseDensity_lower {V : ℝ → ℝ} (hV : Continuous V)
    {T a b c : ℝ} (hT : 0 < T) (hab : a < b) (hc : 0 < c)
    (helliptic : ∀ x∈Ioo a b, |discriminant V T x| < 2)
    (hbound : ∀ x∈Ioo a b, c ≤ phaseDensity V T x) : b-a ≤ 1/(T*c) := by
  have hpiT : 0 < Real.pi*T := mul_pos Real.pi_pos hT
  have hderiv : ∀ x∈Ioo a b, (Real.pi*T)*c ≤ |deriv (floquetPhase V T) x| := by
    intro x hx
    have h := hbound x hx
    exact (by simpa only [mul_comm] using ((le_div_iff₀ hpiT).mp h))
  have hvariation : |floquetPhase V T b-floquetPhase V T a| ≤ Real.pi := by
    apply abs_le.mpr
    constructor <;> dsimp only [floquetPhase]
    · linarith [Real.arccos_nonneg (discriminant V T b/2),Real.arccos_le_pi (discriminant V T a/2)]
    · linarith [Real.arccos_le_pi (discriminant V T b/2),Real.arccos_nonneg (discriminant V T a/2)]
  have hlength := interval_length_le_of_abs_deriv_lower hab (mul_pos hpiT hc)
    (continuous_floquetPhase hV T).continuousOn
    (fun x hx => (differentiableAt_floquetPhase hV T x (helliptic x hx)).differentiableWithinAt)
    hderiv hvariation
  have hid : Real.pi/((Real.pi*T)*c)=1/(T*c) := by field_simp
  simpa only [hid] using hlength

#print axioms interval_length_le_of_abs_deriv_lower
#print axioms differentiableAt_floquetPhase
#print axioms band_length_le_of_phaseDensity_lower

end Cantor.ThinSpectrum.IDS
