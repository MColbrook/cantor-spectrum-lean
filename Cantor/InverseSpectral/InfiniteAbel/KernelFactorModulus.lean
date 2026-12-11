module

public import Cantor.InverseSpectral.InfiniteAbel.HarmonicWeightSquare
public import Cantor.InverseSpectral.InfiniteAbel.OriginalRegularContinuity

/-! # The genuine globally continuous squared modulus of one source factor

Actual Green regular parts remove the apparent critical pole and node
singularity. Endpoints, positive sheet and negative sheet are all kept.
The resulting continuous function has a proved local analytic norm
square on the full resolvent domain, including the actual divisor node.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal Classical

def kernelFactorPolynomial (E : Set ℝ) (x : ℝ) (positive : Bool) (z : ℂ) : ℂ :=
  if x∈E then 1 else if positive then z-(x : ℂ) else 1

def kernelFactorWeight (E : Set ℝ) (D : ∀n,FiniteGapData n) (c x : ℝ) (positive : Bool) (z : ℂ) : ℝ :=
  if x∈E then Real.log ((c+1)/(x+1))+Real.log ‖z-(x : ℂ)‖-originalGreenRegularPart D c z
  else if positive then Real.log ((c+1)/(x+1))-originalGreenRegularPart D c z-originalGreenRegularPart D x z
  else Real.log ((c+1)/(x+1))-originalGreenRegularPart D c z+originalGreenRegularPart D x z

def kernelFactorSquare (E : Set ℝ) (D : ∀n,FiniteGapData n) (c x : ℝ) (positive : Bool) (z : ℂ) : ℝ :=
  if x∈E then ((c+1)/(x+1))*‖z-(x : ℂ)‖*Real.exp (-originalGreenRegularPart D c z)
  else if positive then ((c+1)/(x+1))*‖z-(x : ℂ)‖^2*
    Real.exp (-originalGreenRegularPart D c z-originalGreenRegularPart D x z)
  else ((c+1)/(x+1))*Real.exp (-originalGreenRegularPart D c z+originalGreenRegularPart D x z)

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E) (D : ∀n,FiniteGapData n)
  (labels : ∀n,Fin n≃Fin n)
  (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
  (hden : ∀t∈E,∀r : ℝ,0<r → ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (t-r) (t+r)))
  {c x : ℝ} (hc : (c : ℂ)∈(realCarrier E)ᶜ) (positive : Bool)

include ha hb hE hmin hU hk hk1 hden hc

theorem continuous_kernelFactorSquare : Continuous (kernelFactorSquare E D c x positive) := by
  change Continuous (fun z=>kernelFactorSquare E D c x positive z)
  have hRc := continuous_originalGreenRegularPart enum D labels ha hb hE hmin hU hk hk1 hden hc
  by_cases hx : x∈E
  · simp only [kernelFactorSquare,if_pos hx]
    exact (continuous_const.mul (continuous_id.sub continuous_const).norm).mul (Real.continuous_exp.comp hRc.neg)
  · have hxΩ : (x : ℂ)∈(realCarrier E)ᶜ := fun h=>hx h.2
    have hRx := continuous_originalGreenRegularPart enum D labels ha hb hE hmin hU hk hk1 hden hxΩ
    cases positive <;> simp only [kernelFactorSquare,if_neg hx,Bool.false_eq_true,if_false,if_true]
    · exact continuous_const.mul (Real.continuous_exp.comp (hRc.neg.add hRx))
    · exact (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).mul (Real.continuous_exp.comp (hRc.neg.sub hRx))

omit ha hb hE hmin hU hk hk1 hden hc in
theorem kernelFactorSquare_nonneg (hc0 : 0≤c) (hx0 : 0≤x) (z : ℂ) :
    0≤kernelFactorSquare E D c x positive z := by
  have hN : 0≤(c+1)/(x+1) := by positivity
  unfold kernelFactorSquare
  split_ifs <;> positivity

omit ha hb hE hmin hU hk hk1 hden hc in
theorem analyticOnNhd_kernelFactorPolynomial : AnalyticOnNhd ℂ (kernelFactorPolynomial E x positive) univ := by
  change AnalyticOnNhd ℂ (fun z=>kernelFactorPolynomial E x positive z) univ
  by_cases hx : x∈E
  · simp only [kernelFactorPolynomial,if_pos hx]
    exact analyticOnNhd_const
  · cases positive <;> simp only [kernelFactorPolynomial,if_neg hx,Bool.false_eq_true,if_false,if_true]
    · exact analyticOnNhd_const
    · exact analyticOnNhd_id.sub analyticOnNhd_const

theorem harmonicOnNhd_kernelFactorWeight :
    HarmonicOnNhd (kernelFactorWeight E D c x positive) (realCarrier E)ᶜ := by
  change HarmonicOnNhd (fun z=>kernelFactorWeight E D c x positive z) (realCarrier E)ᶜ
  have hden0 : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using hden 0 hmin.1 1 (by norm_num)
  have hRc := harmonicOnNhd_originalGreenRegularPart enum D labels ha hb hE hmin hU hk hden0 hc
  by_cases hx : x∈E
  · have hLog : HarmonicOnNhd (fun z : ℂ=>Real.log ‖z-(x : ℂ)‖) (realCarrier E)ᶜ := by
      intro z hz
      apply harmonicAt_log_norm_sub_of_finrank_eq_two Complex.finrank_real_complex
      intro heq
      exact hz (heq ▸ ⟨by simp,hx⟩)
    simp only [kernelFactorWeight,if_pos hx]
    exact ((harmonicOnNhd_const _).add hLog).sub hRc
  · have hxΩ : (x : ℂ)∈(realCarrier E)ᶜ := fun h=>hx h.2
    have hRx := harmonicOnNhd_originalGreenRegularPart enum D labels ha hb hE hmin hU hk hden0 hxΩ
    cases positive <;> simp only [kernelFactorWeight,if_neg hx,Bool.false_eq_true,if_false,if_true]
    · exact ((harmonicOnNhd_const _).sub hRc).add hRx
    · exact ((harmonicOnNhd_const _).sub hRc).sub hRx

omit ha hb hE hmin hU hk hk1 hden hc in
theorem kernelFactorSquare_eq_harmonic_weight (hc0 : 0≤c) (hx0 : 0≤x)
    {z : ℂ} (hz : z∈(realCarrier E)ᶜ) :
    kernelFactorSquare E D c x positive z=
      ‖kernelFactorPolynomial E x positive z‖^2*Real.exp (kernelFactorWeight E D c x positive z) := by
  have hN : 0<(c+1)/(x+1) := by positivity
  by_cases hx : x∈E
  · have hzx : z≠(x : ℂ) := fun heq=>hz (heq ▸ ⟨by simp,hx⟩)
    have hn : 0<‖z-(x : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
    simp only [kernelFactorSquare,kernelFactorPolynomial,kernelFactorWeight,if_pos hx,norm_one,one_pow,one_mul,
      Real.exp_sub,Real.exp_add,Real.exp_log hN,Real.exp_log hn,Real.exp_neg]
    ring
  · cases positive <;> simp only [kernelFactorSquare,kernelFactorPolynomial,kernelFactorWeight,if_neg hx,
      Bool.false_eq_true,if_false,if_true,norm_one,one_pow,one_mul,Real.exp_sub,Real.exp_add,Real.exp_log hN,Real.exp_neg]
    all_goals ring

theorem subharmonicOn_kernelFactorSquare (hc0 : 0≤c) (hx0 : 0≤x) :
    SubharmonicOn (kernelFactorSquare E D c x positive) (realCarrier E)ᶜ := by
  have ho : IsOpen (realCarrier E)ᶜ := (isClosed_realCarrier hE).isOpen_compl
  have hWeight := harmonicOnNhd_kernelFactorWeight (x := x) enum D labels ha hb hE hmin hU hk hk1 hden hc positive
  have hPoly : AnalyticOnNhd ℂ (kernelFactorPolynomial E x positive) (realCarrier E)ᶜ := (analyticOnNhd_kernelFactorPolynomial (E := E) (x := x) positive).mono (subset_univ _)
  have hS := subharmonicOn_norm_square_harmonic_weight ho hWeight hPoly
  exact hS.congr ho (fun z hz=>kernelFactorSquare_eq_harmonic_weight (E := E) (D := D) positive hc0 hx0 hz)

#print axioms continuous_kernelFactorSquare
#print axioms kernelFactorSquare_nonneg
#print axioms analyticOnNhd_kernelFactorPolynomial
#print axioms harmonicOnNhd_kernelFactorWeight
#print axioms kernelFactorSquare_eq_harmonic_weight
#print axioms subharmonicOn_kernelFactorSquare

end Cantor.InverseSpectral.InfiniteAbel
