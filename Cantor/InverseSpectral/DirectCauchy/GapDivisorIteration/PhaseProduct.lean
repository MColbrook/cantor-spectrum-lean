module

public import Cantor.InverseSpectral.DirectCauchy.GapDivisorIteration.PhaseDatum
public import Cantor.InverseSpectral.EndpointProduct.Product

/-! # The literal divisor product is the exponential of its signed Cauchy integral

Every interval increment follows from the actual real-variable complex
logarithm primitive. Disjoint Bochner integration gives a genuine HasSum,
and the canonical exponential HasProd theorem identifies the actual
unconditional product. No boundary phase or branch identity is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Set TauCeti
open Cantor.InverseSpectral.EndpointProduct
open scoped Topology BigOperators

theorem interval_integral_cauchy_eq_log_sub (a b : ℝ) {z : ℂ} (hz : 0<z.im) :
    (∫t in a..b,((t:ℂ)-z)⁻¹)=Complex.log ((b:ℂ)-z)-Complex.log ((a:ℂ)-z) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    have hbase : HasDerivAt (fun s : ℝ => (s:ℂ)-z) 1 t := by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using
        Complex.ofRealCLM.hasDerivAt.sub_const z
    have hslit : (t:ℂ)-z∈Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hz.ne'))
    simpa only [one_div] using hbase.clog_real hslit
  · exact (continuous_inverse_real_sub_complex hz.ne').intervalIntegrable a b

theorem signed_interval_integral_cauchy_eq_log_sub (a b : ℝ) {z : ℂ} (hz : 0<z.im) :
    (∫t in Ioo a b,((t:ℂ)-z)⁻¹)-(∫t in Ioo b a,((t:ℂ)-z)⁻¹)=gapLogarithm a b z := by
  rcases le_total a b with hab|hba
  · rw [Ioo_eq_empty_of_le hab,setIntegral_empty,sub_zero,
      ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hab,
      interval_integral_cauchy_eq_log_sub a b hz]
    rfl
  · rw [Ioo_eq_empty_of_le hba,setIntegral_empty,zero_sub,
      ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hba,
      interval_integral_cauchy_eq_log_sub b a hz]
    simp only [gapLogarithm,neg_sub]

theorem hasSum_divisor_logarithms {a b c x : ℕ→ℝ} {A B : ℝ}
    (hdisj : Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (hc : ∀j,c j∈Ioo (a j) (b j)) (hx : ∀j,x j∈Icc (a j) (b j))
    (hcBound : ∀j,c j∈Icc A B) (hxBound : ∀j,x j∈Icc A B)
    {z : ℂ} (hz : 0<z.im) :
    HasSum (fun j => gapLogarithm (c j) (x j) z) (divisorPhaseLog c x z) := by
  let k : ℝ→ℂ := fun t => ((t:ℂ)-z)⁻¹
  have hki : IntegrableOn k (Icc A B) volume :=
    (continuous_inverse_real_sub_complex hz.ne').continuousOn.integrableOn_compact isCompact_Icc
  have hpSub (j : ℕ) : Ioo (c j) (x j)⊆Ioo (a j) (b j) := by
    intro t ht
    exact ⟨(hc j).1.trans ht.1,ht.2.trans_le (hx j).2⟩
  have hnSub (j : ℕ) : Ioo (x j) (c j)⊆Ioo (a j) (b j) := by
    intro t ht
    exact ⟨(hx j).1.trans_lt ht.1,ht.2.trans (hc j).2⟩
  have hpDisj : Pairwise (fun i j => Disjoint (Ioo (c i) (x i)) (Ioo (c j) (x j))) :=
    fun i j hij => (hdisj hij).mono (hpSub i) (hpSub j)
  have hnDisj : Pairwise (fun i j => Disjoint (Ioo (x i) (c i)) (Ioo (x j) (c j))) :=
    fun i j hij => (hdisj hij).mono (hnSub i) (hnSub j)
  have hpBound : divisorPositiveSet c x⊆Icc A B := by
    intro t ht
    obtain ⟨j,hj⟩ := mem_iUnion.mp ht
    exact ⟨(hcBound j).1.trans hj.1.le,hj.2.le.trans (hxBound j).2⟩
  have hnBound : divisorNegativeSet c x⊆Icc A B := by
    intro t ht
    obtain ⟨j,hj⟩ := mem_iUnion.mp ht
    exact ⟨(hxBound j).1.trans hj.1.le,hj.2.le.trans (hcBound j).2⟩
  have hpMeas : MeasurableSet (divisorPositiveSet c x) := MeasurableSet.iUnion (fun _ => measurableSet_Ioo)
  have hnMeas : MeasurableSet (divisorNegativeSet c x) := MeasurableSet.iUnion (fun _ => measurableSet_Ioo)
  have hpi : IntegrableOn k (divisorPositiveSet c x) volume := hki.mono_set hpBound
  have hni : IntegrableOn k (divisorNegativeSet c x) volume := hki.mono_set hnBound
  have hpSum := hasSum_integral_iUnion (fun _ => measurableSet_Ioo) hpDisj hpi
  have hnSum := hasSum_integral_iUnion (fun _ => measurableSet_Ioo) hnDisj hni
  have hrep : divisorPhaseLog c x z=
      (∫t in divisorPositiveSet c x,k t)-(∫t in divisorNegativeSet c x,k t) := by
    have heq : (fun t : ℝ => (divisorPhaseDatum c x t:ℂ)*((t:ℂ)-z)⁻¹)=
        (fun t => (divisorPositiveSet c x).indicator k t-(divisorNegativeSet c x).indicator k t) := by
      funext t
      by_cases hp : t∈divisorPositiveSet c x <;>
        by_cases hn : t∈divisorNegativeSet c x <;>
        simp [divisorPhaseDatum,hp,hn,k]
    rw [divisorPhaseLog,heq,integral_sub (hpi.integrable_indicator hpMeas)
      (hni.integrable_indicator hnMeas),integral_indicator hpMeas,integral_indicator hnMeas]
  rw [hrep]
  have hterm : (fun j => (∫t in Ioo (c j) (x j),k t)-(∫t in Ioo (x j) (c j),k t))=
      (fun j => gapLogarithm (c j) (x j) z) := by
    funext j
    exact signed_interval_integral_cauchy_eq_log_sub (c j) (x j) hz
  have hsub := hpSum.sub hnSum
  rw [hterm] at hsub
  exact hsub

theorem exp_divisorPhaseLog_eq_product {a b c x : ℕ→ℝ} {A B : ℝ}
    (hdisj : Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (hc : ∀j,c j∈Ioo (a j) (b j)) (hx : ∀j,x j∈Icc (a j) (b j))
    (hcBound : ∀j,c j∈Icc A B) (hxBound : ∀j,x j∈Icc A B)
    {z : ℂ} (hz : 0<z.im) :
    Complex.exp (divisorPhaseLog c x z)=∏'j,(z-(x j:ℂ))/(z-(c j:ℂ)) := by
  have hp := (hasSum_divisor_logarithms hdisj hc hx hcBound hxBound hz).cexp
  have heq : (Complex.exp∘(fun j => gapLogarithm (c j) (x j) z))=
      (fun j => (z-(x j:ℂ))/(z-(c j:ℂ))) :=
    funext (fun j => exp_gapLogarithm (c j) (x j) hz)
  rw [heq] at hp
  exact hp.tprod_eq.symm

#print axioms interval_integral_cauchy_eq_log_sub
#print axioms signed_interval_integral_cauchy_eq_log_sub
#print axioms hasSum_divisor_logarithms
#print axioms exp_divisorPhaseLog_eq_product

end Cantor.InverseSpectral.DirectCauchy
