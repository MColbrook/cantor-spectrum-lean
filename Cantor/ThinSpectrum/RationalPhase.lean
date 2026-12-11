module

public import Cantor.ThinSpectrum.WholeLineFloquet
public import Cantor.ThinSpectrum.IDS.BandLength
public import Cantor.ThinSpectrum.BlockGrowth
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Rat.Cast.Order

/-!
# Nearby genuine superperiod edges from rational Floquet phase

Nonzero actual phase derivative and the real intermediate-value theorem give
arbitrarily nearby rational phase. The attributed canonical matrix trace-power
formula then makes that energy an exact edge for an integer-multiple period.
The reused trace-power proof is from the Tau Ceti contributors, Apache-2.0,
canonical commit 2d98ec7a2fe297d5f4efbc5a0425d49d53383ce0.
-/

@[expose] public section

noncomputable section

namespace Cantor.ThinSpectrum

open Set MeasureTheory IDS

theorem exists_near_rational_value {f : ℝ → ℝ} (hfc : Continuous f) {x epsilon : ℝ}
    (hdf : deriv f x≠0) (hepsilon : 0 < epsilon) :
    ∃ z : ℝ, dist z x < epsilon ∧ ∃ q : ℚ, f z=(q:ℝ) := by
  have hex : ∃ y : ℝ, dist y x < epsilon ∧ f y≠f x := by
    by_contra h
    have heq : f=ᶠ[nhds x] (fun _ => f x) := by
      filter_upwards [Metric.ball_mem_nhds x hepsilon] with y hy
      by_contra hne
      exact h ⟨y,hy,hne⟩
    exact hdf (by simpa only [deriv_const] using heq.deriv_eq)
  obtain ⟨y,hy,hneq⟩ := hex
  have hminmax : min (f x) (f y) < max (f x) (f y) := by
    rcases lt_or_gt_of_ne hneq with h | h
    · rw [min_eq_right h.le,max_eq_left h.le]
      exact h
    · rw [min_eq_left h.le,max_eq_right h.le]
      exact h
  obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn hminmax
  obtain ⟨z,hz,hfz⟩ := intermediate_value_uIcc hfc.continuousOn
    (show (q:ℝ)∈uIcc (f x) (f y) from ⟨hq1.le,hq2.le⟩)
  refine ⟨z,?_,q,hfz⟩
  have hyabs : |y-x|<epsilon := by simpa only [Real.dist_eq] using hy
  rw [Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [uIcc_of_le hxy] at hz
    apply abs_lt.mpr
    constructor <;> linarith [hz.1,hz.2,(abs_lt.mp hyabs).1,(abs_lt.mp hyabs).2]
  · rw [uIcc_of_ge hyx] at hz
    apply abs_lt.mpr
    constructor <;> linarith [hz.1,hz.2,(abs_lt.mp hyabs).1,(abs_lt.mp hyabs).2]

theorem deriv_floquetPhase_ne_zero {V : ℝ → ℝ} (hV : Continuous V) {T E : ℝ}
    (hT : 0 < T) (hper : Function.Periodic V T)
    (helliptic : |discriminant V T E|<2) : deriv (floquetPhase V T) E≠0 := by
  obtain ⟨w,hw,_hw0,rho,hrho,hfloquet,hWr⟩ :=
    exists_positive_floquet_solution hV hper helliptic
  have hmass := floquet_period_mass_pos hw hT hWr
  have hid := abs_deriv_floquetPhase hV hw hfloquet hrho hWr hT.le helliptic
  have hpos : 0 < |deriv (floquetPhase V T) E| := by
    rw [hid]
    exact div_pos hmass (mul_pos (by norm_num) hWr)
  exact abs_pos.mp hpos

theorem exists_near_superperiod_edge {V : ℝ → ℝ} (hV : Continuous V) {T E epsilon : ℝ}
    (hT : 0 < T) (hper : Function.Periodic V T) (hepsilon : 0 < epsilon)
    (helliptic : |discriminant V T E|<2) :
    ∃ E' : ℝ, dist E' E < epsilon ∧ ∃ N : ℕ, 0 < N ∧
      |discriminant V ((N:ℝ)*T) E'|=2 := by
  let g := fun e => floquetPhase V T e/Real.pi
  have hgc : Continuous g := (continuous_floquetPhase hV T).div_const _
  have hgd : deriv g E≠0 := by
    have hd := ((differentiableAt_floquetPhase hV T E helliptic).hasDerivAt.div_const Real.pi).deriv
    rw [hd]
    exact div_ne_zero (deriv_floquetPhase_ne_zero hV hT hper helliptic) Real.pi_ne_zero
  have hopen : IsOpen {e : ℝ | |discriminant V T e|<2} :=
    isOpen_lt (continuous_realFundamental_trace hV T).abs continuous_const
  obtain ⟨delta,hdelta,hsub⟩ := Metric.isOpen_iff.mp hopen E helliptic
  obtain ⟨E',hE',q,hq⟩ := exists_near_rational_value hgc hgd (lt_min hepsilon hdelta)
  have hEell : |discriminant V T E'|<2 := hsub (hE'.trans_le (min_le_right _ _))
  refine ⟨E',hE'.trans_le (min_le_left _ _),q.den,q.pos,?_⟩
  let theta := floquetPhase V T E'
  have hphase : theta=(q:ℝ)*Real.pi := (div_eq_iff Real.pi_ne_zero).mp hq
  have hnd : (q.den:ℝ)*(q:ℝ)=(q.num:ℝ) := by
    rw [Rat.cast_def]
    field_simp
  have hangle : (q.den:ℝ)*theta=(q.num:ℝ)*Real.pi := by rw [hphase,← mul_assoc,hnd]
  let A := realFundamental V E' T
  have htr : Matrix.trace A=2*Real.cos theta := by
    have hc : Real.cos theta=discriminant V T E'/2 :=
      Real.cos_arccos (by linarith [(abs_lt.mp hEell).1]) (by linarith [(abs_lt.mp hEell).2])
    rw [hc,matrix2_trace_eq]
    dsimp [A,discriminant]
    ring
  have hp := Matrix.trace_pow_eq_two_mul_cos_fin_two (det_realFundamental hV E' T) htr q.den
  rw [hangle] at hp
  dsimp only [discriminant]
  rw [realFundamental_nat_period hV hper,← matrix2_trace_eq,hp,abs_mul,
    Real.abs_cos_int_mul_pi]
  norm_num

theorem rational_phase_superperiod_scalar {V : ℝ → ℝ} (hV : Continuous V) {T E : ℝ}
    (hper : Function.Periodic V T) (helliptic : |discriminant V T E|<2)
    (q : ℚ) (hq : floquetPhase V T E/Real.pi=(q:ℝ)) :
    realFundamental V E ((q.den:ℝ)*T)=
      Real.cos ((q.num:ℝ)*Real.pi) • (1 : Matrix2) := by
  let theta := floquetPhase V T E
  have hphase : theta=(q:ℝ)*Real.pi := (div_eq_iff Real.pi_ne_zero).mp hq
  have hnd : (q.den:ℝ)*(q:ℝ)=(q.num:ℝ) := by rw [Rat.cast_def]; field_simp
  have hangle : (q.den:ℝ)*theta=(q.num:ℝ)*Real.pi := by rw [hphase,← mul_assoc,hnd]
  have hc : Real.cos theta=discriminant V T E/2 :=
    Real.cos_arccos (by linarith [(abs_lt.mp helliptic).1]) (by linarith [(abs_lt.mp helliptic).2])
  have hsin : Real.sin theta≠0 := by
    intro hz
    have hs := Real.sin_sq_add_cos_sq theta
    rw [hz,hc] at hs
    have hprod : 0 < (2-discriminant V T E)*(2+discriminant V T E) :=
      mul_pos (by linarith [(abs_lt.mp helliptic).2]) (by linarith [(abs_lt.mp helliptic).1])
    nlinarith
  let A := realFundamental V E T
  have htr : Matrix.trace A=2*Real.cos theta := by
    rw [hc,matrix2_trace_eq]
    dsimp [A,discriminant]
    ring
  have hp := Matrix.pow_eq_cos_smul_one_add_fin_two (det_realFundamental hV E T) htr hsin q.den
  rw [hangle,Real.sin_int_mul_pi,zero_div,zero_smul,add_zero] at hp
  rw [realFundamental_nat_period hV hper]
  exact hp

theorem exists_near_superperiod_scalar_edge {V : ℝ → ℝ} (hV : Continuous V) {T E epsilon : ℝ}
    (hT : 0 < T) (hper : Function.Periodic V T) (hepsilon : 0 < epsilon)
    (helliptic : |discriminant V T E|<2) :
    ∃ E' : ℝ, dist E' E < epsilon ∧ ∃ N : ℕ, 0 < N ∧ ∃ rho : ℝ,
      rho^2=1 ∧ realFundamental V E' ((N:ℝ)*T)=rho • (1 : Matrix2) := by
  let g := fun e => floquetPhase V T e/Real.pi
  have hgc : Continuous g := (continuous_floquetPhase hV T).div_const _
  have hgd : deriv g E≠0 := by
    have hd := ((differentiableAt_floquetPhase hV T E helliptic).hasDerivAt.div_const Real.pi).deriv
    rw [hd]
    exact div_ne_zero (deriv_floquetPhase_ne_zero hV hT hper helliptic) Real.pi_ne_zero
  have hopen : IsOpen {e : ℝ | |discriminant V T e|<2} :=
    isOpen_lt (continuous_realFundamental_trace hV T).abs continuous_const
  obtain ⟨delta,hdelta,hsub⟩ := Metric.isOpen_iff.mp hopen E helliptic
  obtain ⟨E',hE',q,hq⟩ := exists_near_rational_value hgc hgd (lt_min hepsilon hdelta)
  have hEell : |discriminant V T E'|<2 := hsub (hE'.trans_le (min_le_right _ _))
  refine ⟨E',hE'.trans_le (min_le_left _ _),q.den,q.pos,Real.cos ((q.num:ℝ)*Real.pi),?_,?_⟩
  · rw [← sq_abs,Real.abs_cos_int_mul_pi]
    norm_num
  · exact rational_phase_superperiod_scalar hV hper hEell q hq

#print axioms exists_near_rational_value
#print axioms deriv_floquetPhase_ne_zero
#print axioms exists_near_superperiod_edge
#print axioms rational_phase_superperiod_scalar
#print axioms exists_near_superperiod_scalar_edge

end Cantor.ThinSpectrum
