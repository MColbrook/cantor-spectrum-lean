module

public import Cantor.InverseSpectral.DirectCauchy.OriginalAnnularDecay

/-! # Constructed continuous carrier cutoffs for the annular decomposition

The radial cutoff is one on the radius-r ball and zero outside radius
2r. Its difference at radii r and 8r is nonnegative, at most one, and
supported in the actual radius-16r, ratio-32 annulus. These are literal
continuous functions on the carrier, suitable for actual Dirichlet tests.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open MeasureTheory Metric Set

def realRadialCutoff (c r t : ℝ) : ℝ := max 0 (min 1 ((2*r-|t-c|)/r))

theorem continuous_realRadialCutoff (c r : ℝ) : Continuous (realRadialCutoff c r) := by
  unfold realRadialCutoff
  fun_prop

theorem realRadialCutoff_mem_Icc (c r t : ℝ) : realRadialCutoff c r t∈Icc 0 1 := by
  refine ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem realRadialCutoff_eq_one {c r t : ℝ} (hr : 0<r) (ht : |t-c|≤r) :
    realRadialCutoff c r t=1 := by
  have hratio : 1≤(2*r-|t-c|)/r := (le_div_iff₀ hr).2 (by linarith)
  simp only [realRadialCutoff,min_eq_left hratio,max_eq_right zero_le_one]

theorem realRadialCutoff_eq_zero {c r t : ℝ} (hr : 0<r) (ht : 2*r≤|t-c|) :
    realRadialCutoff c r t=0 := by
  have hratio : (2*r-|t-c|)/r≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
  exact max_eq_left ((min_le_right _ _).trans hratio)

theorem realRadialCutoff_mono_radius {c r s t : ℝ} (hr : 0<r) (hrs : r≤s) :
    realRadialCutoff c r t≤realRadialCutoff c s t := by
  have hs : 0<s := hr.trans_le hrs
  have hdiv : |t-c|/s≤|t-c|/r := div_le_div_of_nonneg_left (abs_nonneg _) hr hrs
  have hratio : (2*r-|t-c|)/r≤(2*s-|t-c|)/s := by
    rw [sub_div,sub_div,mul_div_cancel_right₀ (2:ℝ) hr.ne',mul_div_cancel_right₀ (2:ℝ) hs.ne']
    linarith
  exact max_le_max_left _ (min_le_min_left _ hratio)

def carrierRadialCutoff (K : Set ℝ) (c r : ℝ) : C(K,ℝ) :=
  ⟨fun x => realRadialCutoff c r x.val,
    (continuous_realRadialCutoff c r).comp continuous_subtypeVal⟩

def carrierAnnularCutoff (K : Set ℝ) (c r : ℝ) : C(K,ℝ) :=
  carrierRadialCutoff K c (8*r)-carrierRadialCutoff K c r

theorem carrierAnnularCutoff_mem_Icc {K : Set ℝ} {c r : ℝ} (hr : 0<r) (x : K) :
    carrierAnnularCutoff K c r x∈Icc 0 1 := by
  have hmono := realRadialCutoff_mono_radius (c:=c) (t:=x.val) hr (by linarith : r≤8*r)
  have hlarge := realRadialCutoff_mem_Icc c (8*r) x.val
  have hsmall := realRadialCutoff_mem_Icc c r x.val
  change realRadialCutoff c (8*r) x.val-realRadialCutoff c r x.val∈Icc 0 1
  exact ⟨by linarith,by linarith [hlarge.2,hsmall.1]⟩

theorem carrierAnnularCutoff_support {K : Set ℝ} {c r : ℝ} (hr : 0<r) (x : K)
    (hx : x.val∉annularCarrier K c (16*r) 32) : carrierAnnularCutoff K c r x=0 := by
  have hlarge : 0<8*r := by positivity
  change realRadialCutoff c (8*r) x.val-realRadialCutoff c r x.val=0
  by_cases hlow : (16*r)/32≤|x.val-c|
  · have hhigh : 16*r < |x.val-c| := by
      by_contra hn
      exact hx ⟨x.property,hlow,le_of_not_gt hn⟩
    rw [realRadialCutoff_eq_zero hlarge (by linarith),realRadialCutoff_eq_zero hr (by linarith)]
    ring
  · have hdist : |x.val-c|<r/2 := by linarith [lt_of_not_ge hlow]
    rw [realRadialCutoff_eq_one hlarge (by linarith),realRadialCutoff_eq_one hr (by linarith)]
    ring

theorem carrierRadialCutoff_near_support {K : Set ℝ} {c r : ℝ} (hr : 0<r) (x : K)
    (hx : x.val∉K∩closedBall c (2*r)) : carrierRadialCutoff K c r x=0 := by
  have hd : 2*r < |x.val-c| := by
    by_contra hn
    apply hx
    exact ⟨x.property,by simpa only [mem_closedBall,Real.dist_eq] using! le_of_not_gt hn⟩
  exact realRadialCutoff_eq_zero hr hd.le

theorem carrierAnnularCutoff_sum (K : Set ℝ) (c r : ℝ) (N : ℕ) (x : K) :
    (∑j∈Finset.range N,carrierAnnularCutoff K c ((8:ℝ)^j*r) x)=
      carrierRadialCutoff K c ((8:ℝ)^N*r) x-carrierRadialCutoff K c r x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    have harg : 8*((8:ℝ)^N*r)=(8:ℝ)^(N+1)*r := by rw [pow_succ];ring
    change (carrierRadialCutoff K c ((8:ℝ)^N*r) x-carrierRadialCutoff K c r x)+
      (carrierRadialCutoff K c (8*((8:ℝ)^N*r)) x-carrierRadialCutoff K c ((8:ℝ)^N*r) x)=_
    rw [harg]
    ring

theorem carrierRadialCutoff_tail_support {K : Set ℝ} (hK : K⊆Icc 0 1)
    {c r : ℝ} (hc : c∈K) (hr : (1:ℝ)/8≤r) (x : K)
    (hx : x.val∉annularCarrier K c 2 32) : 1-carrierRadialCutoff K c r x=0 := by
  have hr0 : 0<r := by linarith
  have ht := hK x.property
  have hct := hK hc
  have hd : |x.val-c|≤1 := abs_le.mpr ⟨by linarith [ht.1,hct.2],by linarith [ht.2,hct.1]⟩
  have hnear : |x.val-c|<(1:ℝ)/16 := by
    by_contra hn
    apply hx
    exact ⟨x.property,by norm_num;exact le_of_not_gt hn,by linarith⟩
  have hone := realRadialCutoff_eq_one hr0 (show |x.val-c|≤r by linarith)
  change 1-realRadialCutoff c r x.val=0
  rw [hone]
  ring

theorem exists_actual_annular_stopping_scale {y : ℝ} (hy : 0<y) :
    ∃N : ℕ,(1:ℝ)/64≤(8:ℝ)^N*y ∧ ∀j<N,(8:ℝ)^j*y<(1:ℝ)/64 := by
  have hex : ∃N : ℕ,(1:ℝ)/64≤(8:ℝ)^N*y := by
    obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt ((1:ℝ)/(64*y)) (by norm_num : (1:ℝ)<8)
    refine ⟨N,?_⟩
    have ht := mul_le_mul_of_nonneg_right hN.le hy.le
    have heq : ((1:ℝ)/(64*y))*y=(1:ℝ)/64 := by field_simp [hy.ne']
    simpa only [heq] using! ht
  refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
  intro j hj
  exact lt_of_not_ge (Nat.find_min hex hj)

#print axioms continuous_realRadialCutoff
#print axioms realRadialCutoff_mem_Icc
#print axioms realRadialCutoff_eq_one
#print axioms realRadialCutoff_eq_zero
#print axioms realRadialCutoff_mono_radius
#print axioms carrierAnnularCutoff_mem_Icc
#print axioms carrierAnnularCutoff_support
#print axioms carrierRadialCutoff_near_support
#print axioms carrierAnnularCutoff_sum
#print axioms carrierRadialCutoff_tail_support
#print axioms exists_actual_annular_stopping_scale

end Cantor.InverseSpectral.DirectCauchy
