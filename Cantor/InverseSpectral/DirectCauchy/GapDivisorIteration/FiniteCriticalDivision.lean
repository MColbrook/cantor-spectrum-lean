module

public import Cantor.InverseSpectral.DirectCauchy.CauchyMajorant.Analyticity
public import Mathlib.Analysis.Calculus.DSlope

/-! # Genuine finite removal of actual Cauchy critical zeros

The recursive functions are literal canonical divided slopes, retaining
the derivative at each removed point. Actual supported Cauchy holomorphy
and canonical analytic divided-slope closure prove whole-domain
analyticity. The exact product identity and unused zeros are derived.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex MeasureTheory Set TauCeti
open Cantor.InverseSpectral.Realization.Boundary
open scoped BigOperators

def finiteCriticalDivision (mu : Measure ℝ) (c : ℕ→ℝ) : ℕ→ℂ→ℂ
  | 0 => resolventTransform mu
  | n+1 => dslope (finiteCriticalDivision mu c n) (c n:ℂ)

theorem finiteCriticalDivision_unused_zero (mu : Measure ℝ) {c : ℕ→ℝ}
    (hc : Function.Injective c) (hzero : ∀j,resolventTransform mu (c j:ℂ)=0)
    (n j : ℕ) (hj : n≤j) : finiteCriticalDivision mu c n (c j:ℂ)=0 := by
  induction n generalizing j with
  | zero => exact hzero j
  | succ n ih =>
    have hne : (c j:ℂ)≠(c n:ℂ) := by
      intro heq
      have h := hc (Complex.ofReal_injective heq)
      omega
    change dslope (finiteCriticalDivision mu c n) (c n:ℂ) (c j:ℂ)=0
    rw [dslope_of_ne _ hne,slope_def_field,ih j (Nat.le_of_succ_le hj),
      ih n le_rfl,sub_self,zero_div]

theorem finiteCriticalDivision_mul_prod (mu : Measure ℝ) {c : ℕ→ℝ}
    (hc : Function.Injective c) (hzero : ∀j,resolventTransform mu (c j:ℂ)=0)
    (n : ℕ) (z : ℂ) :
    finiteCriticalDivision mu c n z*(∏j∈Finset.range n,(z-(c j:ℂ)))=resolventTransform mu z := by
  induction n with
  | zero => simp only [finiteCriticalDivision,Finset.range_zero,Finset.prod_empty,mul_one]
  | succ n ih =>
    have hstep := sub_smul_dslope (finiteCriticalDivision mu c n) (c n:ℂ) z
    rw [finiteCriticalDivision_unused_zero mu hc hzero n n le_rfl,sub_zero] at hstep
    change (z-(c n:ℂ))*finiteCriticalDivision mu c (n+1) z=finiteCriticalDivision mu c n z at hstep
    rw [Finset.prod_range_succ]
    calc
      _=((z-(c n:ℂ))*finiteCriticalDivision mu c (n+1) z)*
          (∏j∈Finset.range n,(z-(c j:ℂ))) := by ring
      _=finiteCriticalDivision mu c n z*(∏j∈Finset.range n,(z-(c j:ℂ))) := by rw [hstep]
      _=resolventTransform mu z := ih

theorem finiteCriticalDivision_eq_quotient (mu : Measure ℝ) {c : ℕ→ℝ}
    (hc : Function.Injective c) (hzero : ∀j,resolventTransform mu (c j:ℂ)=0)
    (n : ℕ) {z : ℂ} (hz : ∀j<n,z≠(c j:ℂ)) :
    finiteCriticalDivision mu c n z=resolventTransform mu z/(∏j∈Finset.range n,(z-(c j:ℂ))) := by
  have hp : (∏j∈Finset.range n,(z-(c j:ℂ)))≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr (hz j (Finset.mem_range.mp hj)))
  exact (eq_div_iff hp).mpr (finiteCriticalDivision_mul_prod mu hc hzero n z)

theorem analyticOnNhd_finiteCriticalDivision {K : Set ℝ} (hK : IsClosed K)
    (mu : Measure ℝ) [IsFiniteMeasure mu] (hs : mu Kᶜ=0) (c : ℕ→ℝ) (n : ℕ) :
    AnalyticOnNhd ℂ (finiteCriticalDivision mu c n) (realCarrier K)ᶜ := by
  induction n with
  | zero =>
    exact (differentiableOn_cauchy_of_closed_carrier_support hK mu hs).analyticOnNhd
      (isClosed_realCarrier hK).isOpen_compl
  | succ n ih => exact ih.dslope (c n:ℂ)

#print axioms finiteCriticalDivision_unused_zero
#print axioms finiteCriticalDivision_mul_prod
#print axioms finiteCriticalDivision_eq_quotient
#print axioms analyticOnNhd_finiteCriticalDivision

end Cantor.InverseSpectral.DirectCauchy
