module

public import Cantor.Operators.RaySquareRoot

/-! # A genuine slit-ray harmonic majorant for the actual Green exhaustion

For a real pole p<B the actual root formula supplies a continuous harmonic
correction. Its domination of log distance is proved algebraically from
the nonnegative real part of the principal root. Perron comparison then
bounds the actual bounded-domain Green function, including slit domains.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.Operators

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Topology

def rayGreenCorrection (B p : ℝ) (z : ℂ) : ℝ :=
  2*Real.log ‖rayRoot B z+(Real.sqrt (B-p):ℂ)‖

def rayGreen (B p : ℝ) (z : ℂ) : ℝ :=
  rayGreenCorrection B p z-poleLog (p:ℂ) z

theorem continuous_rayGreenCorrection {B p : ℝ} (hp : p<B) :
    Continuous (rayGreenCorrection B p) := by
  have ha : 0<Real.sqrt (B-p) := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  exact continuous_const.mul ((continuous_norm_rayRoot_add B _).log
    (fun z=>norm_ne_zero_iff.mpr (rayRoot_add_ne_zero B ha z)))

theorem harmonicOnNhd_rayGreenCorrection {B p : ℝ} (hp : p<B) :
    HarmonicOnNhd (rayGreenCorrection B p) (realRay B)ᶜ := by
  intro z hz
  have ha : 0<Real.sqrt (B-p) := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  have h := ((analyticAt_rayRoot hz).add analyticAt_const).harmonicAt_log_norm
    (rayRoot_add_ne_zero B ha z)
  convert! h.const_smul (c := (2:ℝ)) using 1

theorem poleLog_le_rayGreenCorrection {B p : ℝ} (hp : p<B) {z : ℂ} (hz : z≠(p:ℂ)) :
    poleLog (p:ℂ) z≤rayGreenCorrection B p z := by
  let a := Real.sqrt (B-p)
  have ha : 0<a := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  have ha2 : a^2=B-p := Real.sq_sqrt (sub_pos.mpr hp).le
  let w := rayRoot B z
  have hw : w^2=(B:ℂ)-z := rayRoot_sq B z
  have hwre : 0≤w.re := rayRoot_re_nonneg B z
  have hminus : ‖w-(a:ℂ)‖≤‖w+(a:ℂ)‖ := by
    have hsq : ‖w-(a:ℂ)‖^2≤‖w+(a:ℂ)‖^2 := by
      simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,add_re,add_im,
        ofReal_re,ofReal_im,sub_zero,add_zero]
      nlinarith
    nlinarith [norm_nonneg (w-(a:ℂ)),norm_nonneg (w+(a:ℂ))]
  have hprod : (w+(a:ℂ))*(w-(a:ℂ))=(p:ℂ)-z := by
    have haC : (a:ℂ)^2=((B-p:ℝ):ℂ) := by exact_mod_cast ha2
    calc
      _ = w^2-(a:ℂ)^2 := by ring
      _ = _ := by rw [hw,haC];push_cast;ring
  have hnorm : ‖z-(p:ℂ)‖≤‖w+(a:ℂ)‖^2 := by
    calc
      _ = ‖(p:ℂ)-z‖ := norm_sub_rev _ _
      _ = ‖w+(a:ℂ)‖*‖w-(a:ℂ)‖ := by rw [←hprod,norm_mul]
      _ ≤ _ := by nlinarith [norm_nonneg (w+(a:ℂ))]
  have hlog := Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) hnorm
  rw [Real.log_pow] at hlog
  simpa only [poleLog,rayGreenCorrection,Nat.cast_ofNat,a,w] using hlog

theorem rayGreen_nonneg {B p : ℝ} (hp : p<B) {z : ℂ} (hz : z≠(p:ℂ)) :
    0≤rayGreen B p z := sub_nonneg.mpr (poleLog_le_rayGreenCorrection hp hz)

theorem perronGreen_le_rayGreen {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    {B p : ℝ} (hpB : p<B) (hp : (p:ℂ)∈Ω) (hsub : Ω⊆(realRay B)ᶜ)
    {z : ℂ} (hz : z∈closure Ω) :
    perronGreen Ω (p:ℂ) z≤rayGreen B p z := by
  have hne := perronFamily_nonempty (isBounded_poleLog_frontier hΩ hb hp).bddBelow
  have hcorr := (harmonicOnNhd_rayGreenCorrection hpB).mono hsub
  have hfront : ∀ξ∈frontier Ω,poleLog (p:ℂ) ξ≤rayGreenCorrection B p ξ := by
    intro ξ hξ
    apply poleLog_le_rayGreenCorrection hpB
    intro heq
    subst ξ
    exact (hΩ.frontier_eq.subset hξ).2 hp
  have hle : perronSolution Ω (poleLog (p:ℂ)) z≤rayGreenCorrection B p z := by
    apply perronSolution_le_of_forall_le hne
    intro v hv
    have hv' := mem_perronFamily.mp hv
    exact hv'.1.le_of_le_frontier hΩ hb hv'.2.1 hcorr
      (continuous_rayGreenCorrection hpB).continuousOn
      (fun ξ hξ=>(hv'.2.2 ξ hξ).trans (hfront ξ hξ)) z hz
  exact sub_le_sub_right hle _

#print axioms continuous_rayGreenCorrection
#print axioms harmonicOnNhd_rayGreenCorrection
#print axioms poleLog_le_rayGreenCorrection
#print axioms rayGreen_nonneg
#print axioms perronGreen_le_rayGreen

end Cantor.Operators
