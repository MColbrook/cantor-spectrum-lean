module

public import Cantor.InverseSpectral.InfiniteAbel.DenjoyConnected
public import Cantor.InverseSpectral.InfiniteAbel.GreenDifferential
public import Cantor.InverseSpectral.InfiniteAbel.ReflectedRealCritical
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Genuine harmonic uniqueness from a reflected negative-axis identity

Symmetry forces the normal derivative to vanish on the real axis. The
actual real identity forces its tangential derivative to vanish. The
holomorphic complex differential therefore vanishes on an accumulating
negative sequence, so canonical analytic uniqueness and actual domain
connectedness make the harmonic function identically zero.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric Set TauCeti
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ComplexConjugate

theorem analytic_zero_of_negative_axis {K : Set ℝ} (hK : K⊆Ici (0 : ℝ))
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (realCarrier K)ᶜ)
    (hzero : ∀x : ℝ,x<0 → F (x : ℂ)=0) : EqOn F 0 (realCarrier K)ᶜ := by
  have hm : (-1 : ℝ)∉K := fun h=>by have h0 := hK h;norm_num at h0
  have hmΩ : (-1 : ℂ)∈(realCarrier K)ᶜ := fun h=>hm (by simpa only [neg_re,one_re] using h.2)
  let seq : ℕ → ℂ := fun n=>((-1-(1/2 : ℝ)^n : ℝ) : ℂ)
  have hpow : Tendsto (fun n : ℕ=>(1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hseq : Tendsto seq atTop (𝓝 (-1 : ℂ)) := by
    convert! Complex.continuous_ofReal.continuousAt.tendsto.comp (hpow.const_sub (-1 : ℝ)) using 1 <;> simp
  have hmem : ∀n,seq n∈{z : ℂ|F z=0}\{(-1 : ℂ)} := by
    intro n
    have hpos : 0<(1/2 : ℝ)^n := pow_pos (by norm_num) _
    refine ⟨hzero _ (by linarith),?_⟩
    intro heq
    change ((-1-(1/2 : ℝ)^n : ℝ) : ℂ)=(-1 : ℂ) at heq
    have hre := congrArg Complex.re heq
    simp only [ofReal_re,neg_re,one_re] at hre
    linarith
  exact hF.eqOn_zero_of_preconnected_of_mem_closure (isPreconnected_realCarrier_compl hm) hmΩ
    (mem_closure_of_tendsto hseq (Eventually.of_forall hmem))

theorem harmonic_zero_of_reflected_negative_axis {K : Set ℝ} (hK : IsClosed K)
    (hK0 : K⊆Ici (0 : ℝ)) {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u (realCarrier K)ᶜ) (hconj : ∀z,u (conj z)=u z)
    (hzero : ∀x : ℝ,x<0 → u (x : ℂ)=0) : EqOn u 0 (realCarrier K)ᶜ := by
  have hΩ : IsOpen (realCarrier K)ᶜ := (isClosed_realCarrier hK).isOpen_compl
  have hnegΩ {x : ℝ} (hx : x<0) : (x : ℂ)∈(realCarrier K)ᶜ := by
    intro h
    have h0 : 0≤(x : ℂ).re := hK0 h.2
    exact not_lt_of_ge (by simpa only [ofReal_re] using h0) hx
  have hF := analyticOnNhd_complexGreenDifferential hΩ hu
  have hFneg : ∀x : ℝ,x<0 → complexGreenDifferential u (x : ℂ)=0 := by
    intro x hx
    have hdiff := (hu _ (hnegΩ hx)).1.differentiableAt two_ne_zero
    have heq : (fun t : ℝ=>u (t : ℂ))=ᶠ[𝓝 x] (fun _=>0) := by
      filter_upwards [continuous_id.continuousAt.eventually (gt_mem_nhds hx)] with t ht
      exact hzero t ht
    have hd : deriv (fun t : ℝ=>u (t : ℂ)) x=0 := by rw [heq.deriv_eq];simp
    have hD := fderiv_eq_zero_of_reflected_real_deriv hdiff hconj hd
    rw [complexGreenDifferential_eq_neg_partial hdiff,hD]
    simp
  have hFzero := analytic_zero_of_negative_axis hK0 hF hFneg
  have hD : ∀z∈(realCarrier K)ᶜ,fderiv ℝ u z=0 := by
    intro z hz
    ext v
    have h := re_complexGreenDifferential_mul ((hu z hz).1.differentiableAt two_ne_zero) v
    rw [hFzero hz,Pi.zero_apply,zero_mul,zero_re] at h
    change fderiv ℝ u z v=0
    linarith
  have hm : (-1 : ℝ)∉K := fun h=>by have h0 := hK0 h;norm_num at h0
  change EqOn u (fun _ : ℂ=>(0 : ℝ)) (realCarrier K)ᶜ
  exact hΩ.eqOn_of_fderiv_eq (isPreconnected_realCarrier_compl hm)
    (fun z hz=>(hu z hz).1.differentiableAt two_ne_zero |>.differentiableWithinAt)
    (differentiableOn_const (0 : ℝ)) (fun z hz=>by
      have hc : HasFDerivAt (fun _ : ℂ=>(0 : ℝ)) (0 : ℂ →L[ℝ] ℝ) z := hasFDerivAt_const _ _
      exact (hD z hz).trans hc.fderiv.symm)
    (hnegΩ (by norm_num : (-1 : ℝ)<0)) (hzero (-1) (by norm_num))

#print axioms analytic_zero_of_negative_axis
#print axioms harmonic_zero_of_reflected_negative_axis

end Cantor.InverseSpectral.InfiniteAbel
