module

public import Cantor.InverseSpectral.InfiniteAbel.NegativeBaseDivisorBudget
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # The genuine normally convergent signed Green series at physical -1

The first divisor semicircle has sign +1, the second sign -1. Actual
negative-base Green logarithms have a common summable compact majorant
over the entire divisor torus. Thus their signed series really converges
normally on the slit plane, and its exponential is an actual convergent
product. These facts alone assert no character or evaluation identity.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory UpperHalfPlane
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal BigOperators

def divisorSheetSign (theta : Real.Angle) : ℂ := if 0 ≤ theta.sin then 1 else -1

theorem norm_divisorSheetSign_mul (theta : Real.Angle) (z : ℂ) :
    ‖divisorSheetSign theta*z‖ = ‖z‖ := by
  by_cases h : 0 ≤ theta.sin <;> simp [divisorSheetSign, h]

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa G : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))
  (hG : ∀ n, (∑ j : Fin n, ((D n).right j-(D n).left j)) ≤ G)
  {s : ℕ → ℕ} (hs : StrictMono s) {c : ℕ → ℝ}
  (hroot : ∀ j, Tendsto (fun n => extendedCriticalRoot D labels
    (fun i => (enum i).left) (s n) j) atTop (𝓝 (c j)))

def signedNegativeGreenTerm (j : ℕ) (theta : Divisors ℕ) (z : ℂ) : ℂ :=
  divisorSheetSign (theta j) * negativeBaseGreenLog enum D labels ha hb hE hmin hU hk
    (by simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num))
    (gapNode (enum j).left (enum j).right (theta j))
    ((hmin.2 (enum j).left_mem).trans (gapNode_mem_Icc (enum j).left_lt_right.le (theta j)).1) z

def signedNegativeGreenLog (theta : Divisors ℕ) (z : ℂ) : ℂ :=
  ∑' j, signedNegativeGreenTerm enum D labels ha hb hE hmin hU hk hden j theta z

include ha hb hE hmin hU hk hk1 hden hG hs hroot

theorem exists_uniform_signedNegativeGreen_majorant {K : Set ℂ}
    (hK : IsCompact K) (hsub : K ⊆ (realRay 0)ᶜ) :
    ∃ m : ℕ → ℝ, Summable m ∧ (∀ j, 0 ≤ m j) ∧
      ∀ j : ℕ, ∀ theta : Divisors ℕ, ∀ z ∈ K,
        ‖signedNegativeGreenTerm enum D labels ha hb hE hmin hU hk hden j theta z‖ ≤ m j := by
  obtain ⟨m, hm, hm0, hbnd⟩ := exists_uniform_negativeBaseGreenLog_majorant enum D labels ha hb
    hE hmin hU hk hk1 hden hG hs hroot hK hsub
  refine ⟨m, hm, hm0, fun j theta z hz => ?_⟩
  unfold signedNegativeGreenTerm
  rw [norm_divisorSheetSign_mul]
  exact hbnd j theta z hz

theorem summable_signedNegativeGreenTerm (theta : Divisors ℕ) {z : ℂ} (hz : z ∉ realRay 0) :
    Summable (fun j => signedNegativeGreenTerm enum D labels ha hb hE hmin hU hk hden j theta z) := by
  obtain ⟨m, hm, _, hbnd⟩ := exists_uniform_signedNegativeGreen_majorant enum D labels ha hb
    hE hmin hU hk hk1 hden hG hs hroot (isCompact_singleton : IsCompact ({z} : Set ℂ))
    (by intro w hw; exact hw ▸ hz)
  exact hm.of_norm_bounded (fun j => hbnd j theta z (by simp))

theorem hasSumUniformlyOn_signedNegativeGreenLog {K : Set ℂ}
    (hK : IsCompact K) (hsub : K ⊆ (realRay 0)ᶜ) :
    HasSumUniformlyOn (fun j (p : Divisors ℕ × ℂ) =>
      signedNegativeGreenTerm enum D labels ha hb hE hmin hU hk hden j p.1 p.2)
      (fun p => signedNegativeGreenLog enum D labels ha hb hE hmin hU hk hden p.1 p.2) (univ ×ˢ K) := by
  obtain ⟨m, hm, _, hbnd⟩ := exists_uniform_signedNegativeGreen_majorant enum D labels ha hb
    hE hmin hU hk hk1 hden hG hs hroot hK hsub
  exact HasSumUniformlyOn.of_norm_le_summable hm (fun j p hp => hbnd j p.1 p.2 hp.2)

theorem analyticOnNhd_signedNegativeGreenLog (theta : Divisors ℕ) :
    AnalyticOnNhd ℂ (signedNegativeGreenLog enum D labels ha hb hE hmin hU hk hden theta) (realRay 0)ᶜ := by
  have ho : IsOpen (realRay 0)ᶜ := (isClosed_realRay 0).isOpen_compl
  have hterm (j : ℕ) : DifferentiableOn ℂ
      (signedNegativeGreenTerm enum D labels ha hb hE hmin hU hk hden j theta) (realRay 0)ᶜ := by
    exact (analyticOnNhd_const.mul (negativeBaseGreenLog_spec enum D labels ha hb hE hmin hU hk
      (by simpa only [mul_one, zero_sub, zero_add] using hden 0 hmin.1 1 (by norm_num)) _ _).1).differentiableOn
  have hconv : TendstoLocallyUniformlyOn (fun S : Finset ℕ => fun z =>
      ∑ j ∈ S, signedNegativeGreenTerm enum D labels ha hb hE hmin hU hk hden j theta z)
      (signedNegativeGreenLog enum D labels ha hb hE hmin hU hk hden theta) atTop (realRay 0)ᶜ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact ho]
    intro K hsub hK
    obtain ⟨m, hm, _, hbnd⟩ := exists_uniform_signedNegativeGreen_majorant enum D labels ha hb
      hE hmin hU hk hk1 hden hG hs hroot hK hsub
    exact tendstoUniformlyOn_tsum hm (fun j z hz => hbnd j theta z hz)
  exact (hconv.differentiableOn (Eventually.of_forall
    (fun S : Finset ℕ => DifferentiableOn.fun_sum (fun j _ => hterm j))) ho).analyticOnNhd ho

def signedNegativeGreenProduct (theta : Divisors ℕ) (z : ℂ) : ℂ :=
  Complex.exp (signedNegativeGreenLog enum D labels ha hb hE hmin hU hk hden theta z)

theorem hasProd_signedNegativeGreenProduct (theta : Divisors ℕ) {z : ℂ} (hz : z ∉ realRay 0) :
    HasProd (fun j => Complex.exp (signedNegativeGreenTerm enum D labels ha hb hE hmin hU hk hden j theta z))
      (signedNegativeGreenProduct enum D labels ha hb hE hmin hU hk hden theta z) := by
  have hsum := summable_signedNegativeGreenTerm enum D labels ha hb hE hmin hU hk hk1 hden hG hs hroot theta hz
  have ht := (Complex.continuous_exp.tendsto
    (∑' j, signedNegativeGreenTerm enum D labels ha hb hE hmin hU hk hden j theta z)).comp hsum.hasSum
  unfold HasProd signedNegativeGreenProduct
  convert! ht using 1
  funext S
  exact (Complex.exp_sum S (fun j => signedNegativeGreenTerm enum D labels ha hb hE hmin hU hk hden j theta z)).symm

theorem analyticOnNhd_signedNegativeGreenProduct (theta : Divisors ℕ) :
    AnalyticOnNhd ℂ (signedNegativeGreenProduct enum D labels ha hb hE hmin hU hk hden theta) (realRay 0)ᶜ :=
  (analyticOnNhd_signedNegativeGreenLog enum D labels ha hb hE hmin hU hk hk1 hden hG hs hroot theta).cexp

#print axioms norm_divisorSheetSign_mul
#print axioms exists_uniform_signedNegativeGreen_majorant
#print axioms summable_signedNegativeGreenTerm
#print axioms hasSumUniformlyOn_signedNegativeGreenLog
#print axioms analyticOnNhd_signedNegativeGreenLog
#print axioms hasProd_signedNegativeGreenProduct
#print axioms analyticOnNhd_signedNegativeGreenProduct

end Cantor.InverseSpectral.InfiniteAbel
