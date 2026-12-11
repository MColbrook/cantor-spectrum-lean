module

public import Cantor.InverseSpectral.DirectCauchy.GapDivisorIteration.NodeGeometry
public import TauCeti.Analysis.Normed.Module.MultipliableUniformlyOn
public import TauCeti.Analysis.SpecialFunctions.Log.Summable

/-! # The genuine product over the other divisor gaps

The canonical uniform-product M-test supplies actual local continuity.
The real positive product is the exponential of its summable real logs.
This uses the pinned Tau Ceti uniform-product and log-summability proofs
with attribution; no tail-continuity or nonvanishing premise is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter Metric Set TauCeti
open scoped Topology BigOperators

def gapTailFactor (c x : ℕ→ℝ) (k n : ℕ) (z : ℂ) : ℂ :=
  if n=k then 1 else (z-(x n:ℂ))/(z-(c n:ℂ))

def gapTailProduct (c x : ℕ→ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ∏'n,gapTailFactor c x k n z

theorem gapTailFactor_norm_sub_one_le (c x : ℕ→ℝ) (k n : ℕ)
    {z : ℂ} {delta : ℝ} (hd : 0<delta)
    (hden : n≠k → delta≤‖z-(c n:ℂ)‖) :
    ‖gapTailFactor c x k n z-1‖≤|c n-x n| * delta⁻¹ := by
  classical
  by_cases hn : n=k
  · simp only [gapTailFactor,if_pos hn,sub_self,norm_zero]
    positivity
  · have hn0 : z-(c n:ℂ)≠0 := norm_pos_iff.mp (hd.trans_le (hden hn))
    have heq : gapTailFactor c x k n z-1=((c n-x n:ℝ):ℂ)/(z-(c n:ℂ)) := by
      rw [gapTailFactor,if_neg hn]
      field_simp [hn0]
      <;> push_cast <;> ring
    rw [heq,norm_div,Complex.norm_real,Real.norm_eq_abs]
    simpa only [div_eq_mul_inv] using
      div_le_div_of_nonneg_left (abs_nonneg _) hd (hden hn)

theorem continuousAt_gapTailProduct {c x : ℕ→ℝ}
    (hs : Summable (fun n => |c n-x n|)) (k : ℕ)
    {t delta : ℝ} (hd : 0<delta)
    (hsep : ∀n,n≠k → 2*delta≤|t-c n|) :
    ContinuousAt (gapTailProduct c x k) (t:ℂ) := by
  classical
  let B : Set ℂ := closedBall (t:ℂ) delta
  have hden (n : ℕ) (hn : n≠k) (z : ℂ) (hz : z∈B) : delta≤‖z-(c n:ℂ)‖ := by
    have hz' : ‖z-(t:ℂ)‖≤delta := by simpa only [B,mem_closedBall,dist_eq_norm] using hz
    have htri := dist_triangle (t:ℂ) z (c n:ℂ)
    simp only [dist_eq_norm,norm_sub_rev (t:ℂ) z,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs] at htri
    have hs' := hsep n hn
    nlinarith
  have hc (n : ℕ) : ContinuousOn (fun z => gapTailFactor c x k n z-1) B := by
    by_cases hn : n=k
    · simp only [gapTailFactor,if_pos hn,sub_self]
      exact continuousOn_const
    · have hne (z : ℂ) (hz : z∈B) : z-(c n:ℂ)≠0 :=
        norm_pos_iff.mp (hd.trans_le (hden n hn z hz))
      simpa only [gapTailFactor,if_neg hn,Pi.sub_apply,Pi.div_apply,id_eq] using!
        (((continuousOn_id.sub continuousOn_const).div
          (continuousOn_id.sub continuousOn_const) hne).sub continuousOn_const)
  have hp := Summable.hasProdUniformlyOn_one_add (f:=fun n z => gapTailFactor c x k n z-1)
    (isCompact_closedBall (t:ℂ) delta) (hs.mul_right delta⁻¹)
    (Eventually.of_forall (fun n z hz => gapTailFactor_norm_sub_one_le c x k n hd
      (fun hn => hden n hn z hz))) hc
  have hone (n : ℕ) (z : ℂ) : 1+(gapTailFactor c x k n z-1)=gapTailFactor c x k n z := by ring
  simp_rw [hone] at hp
  have hcts (S : Finset ℕ) : ContinuousOn (fun z => ∏n∈S,gapTailFactor c x k n z) B := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (continuousOn_const : ContinuousOn (fun _ : ℂ => (1:ℂ)) B)
    | @insert n S hn ih =>
      simp only [Finset.prod_insert hn]
      have hcn : ContinuousOn (gapTailFactor c x k n) B := by
        convert! (hc n).add (continuousOn_const : ContinuousOn (fun _ : ℂ => (1:ℂ)) B) using 1
        funext z
        simp only [Pi.add_apply]
        ring
      exact hcn.mul ih
  have hcont := hp.tendstoUniformlyOn.continuousOn (Eventually.of_forall hcts).frequently
  exact hcont.continuousAt (closedBall_mem_nhds _ hd)

theorem gapTailProduct_real_pos {c x : ℕ→ℝ}
    (hs : Summable (fun n => |c n-x n|)) (k : ℕ)
    {t delta : ℝ} (hd : 0<delta)
    (hsep : ∀n,n≠k → delta≤|t-c n|)
    (hpos : ∀n,n≠k → 0<(t-x n)/(t-c n)) :
    ∃P : ℝ,0<P ∧ gapTailProduct c x k (t:ℂ)=(P:ℂ) := by
  classical
  let f : ℕ→ℝ := fun n => if n=k then 1 else (t-x n)/(t-c n)
  have hf (n : ℕ) : 0<f n := by
    by_cases hn : n=k
    · simp only [f,if_pos hn];norm_num
    · simpa only [f,if_neg hn] using! hpos n hn
  have hcast (n : ℕ) : (f n:ℂ)=gapTailFactor c x k n (t:ℂ) := by
    by_cases hn : n=k <;> simp only [f,gapTailFactor,hn,ite_true,ite_false,
      Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_sub]
  have hsum : Summable (fun n => |f n-1|) := by
    apply (hs.mul_right delta⁻¹).of_nonneg_of_le (fun n => abs_nonneg _)
    intro n
    have hb := gapTailFactor_norm_sub_one_le c x k n (z:=(t:ℂ)) hd (fun hn => by
      simpa only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hsep n hn)
    rw [←hcast n] at hb
    exact_mod_cast hb
  have hlogs := summable_log_of_summable_abs_sub_one hsum
  let P : ℝ := Real.exp (∑'n,Real.log (f n))
  have hp : HasProd (fun n => Real.exp (Real.log (f n))) P := by
    unfold HasProd
    convert! (Real.continuous_exp.tendsto (∑'n,Real.log (f n))).comp hlogs.hasSum using 1
    funext S
    exact (Real.exp_sum S (fun n => Real.log (f n))).symm
  have hp' : HasProd f P := hp.congr_fun (fun n => (Real.exp_log (hf n)).symm)
  have hpC := hp'.map Complex.ofRealHom Complex.continuous_ofReal
  have hpC' : HasProd (fun n => gapTailFactor c x k n (t:ℂ)) (P:ℂ) := by
    change HasProd (fun n => (f n:ℂ)) (P:ℂ) at hpC
    exact hpC.congr_fun (fun n => (hcast n).symm)
  exact ⟨P,Real.exp_pos _,hpC'.tprod_eq⟩

#print axioms gapTailFactor_norm_sub_one_le
#print axioms continuousAt_gapTailProduct
#print axioms gapTailProduct_real_pos

end Cantor.InverseSpectral.DirectCauchy
