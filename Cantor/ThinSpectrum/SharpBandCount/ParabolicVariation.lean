module

public import Cantor.ThinSpectrum.SharpBandCount.ParabolicAlgebra
public import Cantor.ThinSpectrum.IDS.TraceVariation
public import Cantor.ThinSpectrum.FloquetBounds
public import Cantor.Operators.PeriodicMonodromy

/-! # A stationary actual band edge has scalar monodromy

Actual parameter variation in a fixed parabolic frame gives the trace
derivative as a nonzero period mass. No elliptic phase formula is used at
an endpoint and no differentiable eigenvector branch is assumed.
-/

@[expose] public noncomputable section

namespace Cantor.ThinSpectrum.SharpBandCount

open IDS TauCeti MeasureTheory Cantor.Operators

theorem flow_eigenvector_period_mass_pos {V : ℝ→ℝ} (hV : Continuous V)
    {E T s : ℝ} (hper : Function.Periodic V T) (hT : 0<T) (hs : s^2=1)
    {p : PhaseSpace} (hp : p≠0) (hUp : firstOrderFlow V E T p=s • p) :
    0 < ∫ t in 0..T, ((firstOrderFlow V E t p).1)^2 := by
  let w : ℝ→ℂ := (p.1:ℂ) • hillWI (-V) (E:ℂ)+(p.2:ℂ) • hillWII (-V) (E:ℂ)
  have hw : IsHillSolution (-V) (E:ℂ) w :=
    ((isHillSolution_hillWI (-V) (E:ℂ)).smul (p.1:ℂ)).add
      ((isHillSolution_hillWII (-V) (E:ℂ)).smul (p.2:ℂ))
  have h0 : w 0=(p.1:ℂ) := by simp [w,hillWI_zero hV.neg]
  have hd0 : deriv w 0=(p.2:ℂ) := deriv_smul_hillWI_add_smul_hillWII_zero hV.neg _ _
  have hpair (t : ℝ) : ((w t).re,(deriv w t).re)=firstOrderFlow V E t p := by
    simpa only [h0,hd0,Complex.ofReal_re,Prod.eta] using hill_re_eq_flow hV hw t
  have himpair (t : ℝ) : ((w t).im,(deriv w t).im)=0 := by
    have h := hill_im_eq_flow hV hw t
    have hz : ((w 0).im,(deriv w 0).im)=(0:PhaseSpace) := by simp [h0,hd0]
    rw [hz,map_zero] at h
    exact h
  have hrT := (hpair T).trans hUp
  have hiT := himpair T
  have hWT : w T=((s*p.1:ℝ):ℂ) := by
    apply Complex.ext
    · simpa only [Complex.ofReal_re,Prod.smul_fst,smul_eq_mul] using congrArg Prod.fst hrT
    · simpa only [Complex.ofReal_im,Prod.fst_zero] using congrArg Prod.fst hiT
  have hdWT : deriv w T=((s*p.2:ℝ):ℂ) := by
    apply Complex.ext
    · simpa only [Complex.ofReal_re,Prod.smul_snd,smul_eq_mul] using congrArg Prod.snd hrT
    · simpa only [Complex.ofReal_im,Prod.snd_zero] using congrArg Prod.snd hiT
  have hQper : Function.Periodic (-V) T := by intro x; simpa using congrArg Neg.neg (hper x)
  have hFloquet : ∀ t,w (t+T)=(s:ℂ)*w t :=
    (hw.forall_add_eq_mul_iff hV.neg hQper (s:ℂ)).mpr
      ⟨by rw [hWT,h0,Complex.ofReal_mul],by rw [hdWT,hd0,Complex.ofReal_mul]⟩
  have hwne : w≠0 := by
    intro hwzero
    have hp1 : p.1=0 := by
      apply Complex.ofReal_injective
      calc (p.1:ℂ)=w 0 := h0.symm
           _=0 := by rw [hwzero];rfl
           _=(0:ℝ) := rfl
    have hp2 : p.2=0 := by
      apply Complex.ofReal_injective
      calc (p.2:ℂ)=deriv w 0 := hd0.symm
           _=0 := by rw [hwzero];simp
           _=(0:ℝ) := rfl
    exact hp (Prod.ext hp1 hp2)
  have hmass := unit_floquet_period_mass_pos hw hT hwne hFloquet
    (by simpa only [Complex.ofReal_re,Complex.ofReal_im,zero_pow (by decide : (2:ℕ)≠0),add_zero] using hs)
  have heq : (∫ t in 0..T, ((firstOrderFlow V E t p).1)^2)=(∫ t in 0..T, ‖w t‖^2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    calc
      ((firstOrderFlow V E t p).1)^2=((w t).re)^2 :=
        congrArg (fun x : ℝ=>x^2) (congrArg Prod.fst (hpair t)).symm
      _=‖w t‖^2 := by
        have him : (w t).im=0 := congrArg Prod.fst (himpair t)
        rw [Complex.sq_norm,Complex.normSq_apply,him]
        ring
  rwa [heq]

theorem deriv_discriminant_ne_zero_of_parabolic_frame {V : ℝ→ℝ} (hV : Continuous V)
    {E T s : ℝ} (hper : Function.Periodic V T) (hT : 0<T) (hs : s^2=1)
    (p q : PhaseSpace) (hW : wronskianForm p q≠0)
    (hUp : firstOrderFlow V E T p=s • p) (hUq : firstOrderFlow V E T q=p+s • q) :
    deriv (discriminant V T) E≠0 := by
  let D := deriv (fun e=>firstOrderFlow V e T) E
  have hpq := wronskian_energy_variation hV E T p q
  have hqp := wronskian_energy_variation hV E T q p
  have hcross : wronskianForm (s • p) (D q)=wronskianForm (p+s • q) (D p) := by
    rw [←hUp,←hUq]
    exact hpq.trans (by simpa only [mul_comm] using hqp.symm)
  have ht := parabolic_trace_variation D p q s hs hcross
  have hpp := wronskian_energy_variation hV E T p p
  rw [hUp] at hpp
  change wronskianForm (s • p) (D p)=_ at hpp
  rw [hpp] at ht
  have hp : p≠0 := by intro hz;apply hW;rw [hz];simp [wronskianForm_apply]
  have hm := flow_eigenvector_period_mass_pos hV hper hT hs hp hUp
  intro hd
  have htrace : operatorTrace D=0 := by
    simpa only [(hasDerivAt_discriminant hV E T).deriv] using hd
  rw [htrace,mul_zero] at ht
  simp only [pow_two] at hm
  linarith

theorem scalar_monodromy_of_stationary_edge {V : ℝ→ℝ} (hV : Continuous V)
    {E T s : ℝ} (hper : Function.Periodic V T) (hT : 0<T) (hs : s^2=1)
    (htr : discriminant V T E=2*s) (hstationary : deriv (discriminant V T) E=0) :
    realFundamental V E T=s • (1:Matrix2) := by
  by_contra hn
  obtain ⟨p,q,hW,hMp,hMq⟩ := exists_parabolic_frame (realFundamental V E T) s hs
    (det_realFundamental hV E T) htr hn
  have hUp : firstOrderFlow V E T p=s • p := by rw [firstOrderFlow_apply hV];exact hMp
  have hUq : firstOrderFlow V E T q=p+s • q := by rw [firstOrderFlow_apply hV];exact hMq
  exact deriv_discriminant_ne_zero_of_parabolic_frame hV hper hT hs p q hW hUp hUq hstationary

theorem double_period_identity_of_stationary_edge {V : ℝ→ℝ} (hV : Continuous V)
    {E T : ℝ} (hper : Function.Periodic V T) (hT : 0<T)
    (hedge : |discriminant V T E|=2) (hstationary : deriv (discriminant V T) E=0) :
    realFundamental V E (2*T)=1 := by
  let s := discriminant V T E/2
  have hsq := congrArg (fun x : ℝ=>x^2) hedge
  rw [sq_abs] at hsq
  have hs : s^2=1 := by dsimp [s];nlinarith
  have htr : discriminant V T E=2*s := by dsimp [s];ring
  have hscalar := scalar_monodromy_of_stationary_edge hV hper hT hs htr hstationary
  have hpower := realFundamental_nat_period hV hper E 2
  norm_num only [Nat.cast_ofNat,pow_two] at hpower
  rw [hpower,hscalar]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> nlinarith [hs]

#print axioms flow_eigenvector_period_mass_pos
#print axioms scalar_monodromy_of_stationary_edge
#print axioms double_period_identity_of_stationary_edge

end Cantor.ThinSpectrum.SharpBandCount
