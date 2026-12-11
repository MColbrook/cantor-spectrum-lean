module

public import Cantor.InverseSpectral.DirectCauchy.CarrierAnnularCutoffs
public import Cantor.InverseSpectral.DirectCauchy.CarrierAverageControl
public import Cantor.InverseSpectral.DirectCauchy.OriginalNearIntegral

/-! # Actual vertical harmonic extension is controlled by carrier averages

A constructed finite stopping scale gives a telescoping continuous
partition: a near cutoff, nonnegative annular differences and a final
outer remainder. The original-data near estimate bounds the first term;
the actual annular contraction bounds the remaining terms by a geometric
series. The only datum-dependent supporting input is the literal bound
on all real-ball averages of the given continuous carrier datum.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem actual_original_vertical_integral_le_carrier_averages {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (nu : Measure (compactSpectrum E)) (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    (mu : ℂ→Measure (compactSpectrum E))
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p)) :
    ∃C : ℝ,0≤C ∧ ∀c∈compactSpectrum E,∀y : ℝ,0<y → y≤1/128 →
      ∀f : C(compactSpectrum E,ℝ),(∀x,0≤f x) →
      ∀M : ℝ,0≤M →
      (∀R : ℝ,0<R →
        (∫t in ball c R,zeroExtendCarrierData f t∂nu.map Subtype.val)≤
          M*(nu.map Subtype.val).real (ball c R)) →
      (∫x,f x∂mu ((c:ℂ)+(y:ℂ)*I))≤C*M := by
  classical
  have hK := isCompact_compactSpectrum hE hmin
  have hK01 := compactSpectrum_subset_unit_interval hmin
  letI : CompactSpace (compactSpectrum E) := isCompact_iff_compactSpace.mp hK
  letI : IsProbabilityMeasure nu := hnu.1
  obtain ⟨C0,hC0,hnear⟩ := actual_original_near_test_integral_bound hE hmin hU hk hden nu hnu mu hmu
  obtain ⟨C1,q,hC1,hq,hann⟩ := actual_original_annular_test_geometric_decay hE hmin hU hk hden nu hnu mu hmu
  refine ⟨C0+C1/(1-q)+C1,
    add_nonneg (add_nonneg hC0 (div_nonneg hC1 (sub_pos.mpr hq.2).le)) hC1,?_⟩
  intro c hc y hy hy1 f hf M hM havg
  let p : ℂ := (c:ℂ)+(y:ℂ)*I
  letI : IsProbabilityMeasure (mu p) := (hmu p).1
  have hp : ‖p-(c:ℂ)‖=y := by simp [p,abs_of_pos hy]
  obtain ⟨N,hN,hsmall⟩ := exists_actual_annular_stopping_scale hy
  let r : ℕ→ℝ := fun j => (8:ℝ)^j*(8*y)
  let g0 : C(compactSpectrum E,ℝ) := carrierRadialCutoff (compactSpectrum E) c (8*y)*f
  let g : ℕ→C(compactSpectrum E,ℝ) := fun j => carrierAnnularCutoff (compactSpectrum E) c (r j)*f
  let gt : C(compactSpectrum E,ℝ) := (1-carrierRadialCutoff (compactSpectrum E) c (r N))*f
  have hr (j : ℕ) : 0<r j := by dsimp only [r];positivity
  have hgi (j : ℕ) : Integrable (g j) (mu p) := by
    simpa using! (g j).continuous.continuousOn.integrableOn_compact (μ:=mu p) isCompact_univ
  have hg0i : Integrable g0 (mu p) := by
    simpa using! g0.continuous.continuousOn.integrableOn_compact (μ:=mu p) isCompact_univ
  have hgti : Integrable gt (mu p) := by
    simpa using! gt.continuous.continuousOn.integrableOn_compact (μ:=mu p) isCompact_univ
  have hg0range (x : compactSpectrum E) : g0 x∈Icc 0 (f x) := by
    have ht := realRadialCutoff_mem_Icc c (8*y) x.val
    change realRadialCutoff c (8*y) x.val*f x∈Icc 0 (f x)
    exact ⟨mul_nonneg ht.1 (hf x),by simpa using! mul_le_mul_of_nonneg_right ht.2 (hf x)⟩
  have hgrange (j : ℕ) (x : compactSpectrum E) : g j x∈Icc 0 (f x) := by
    have ht := carrierAnnularCutoff_mem_Icc (c:=c) (hr j) x
    change carrierAnnularCutoff (compactSpectrum E) c (r j) x*f x∈Icc 0 (f x)
    exact ⟨mul_nonneg ht.1 (hf x),by simpa using! mul_le_mul_of_nonneg_right ht.2 (hf x)⟩
  have hgtrange (x : compactSpectrum E) : gt x∈Icc 0 (f x) := by
    have ht := realRadialCutoff_mem_Icc c (r N) x.val
    change (1-realRadialCutoff c (r N) x.val)*f x∈Icc 0 (f x)
    refine ⟨mul_nonneg (by linarith [ht.2]) (hf x),?_⟩
    have hh := mul_le_mul_of_nonneg_right (show 1-realRadialCutoff c (r N) x.val≤1 by linarith [ht.1]) (hf x)
    simpa using! hh
  have hg0s (x : compactSpectrum E) (hx : x.val∉compactSpectrum E∩closedBall c (16*y)) : g0 x=0 := by
    change carrierRadialCutoff (compactSpectrum E) c (8*y) x*f x=0
    rw [carrierRadialCutoff_near_support (by positivity : 0<8*y) x (by convert hx using 1 <;> ring)]
    ring
  have hg0av : (∫x,g0 x∂nu)≤M*(nu.map Subtype.val).real (ball c (32*y)) := by
    apply (continuous_carrier_supported_integral_le hK.isClosed nu f g0 (fun x => (hg0range x).2) ?_).trans
      (havg (32*y) (by positivity))
    intro x hx
    apply hg0s x
    intro ht
    apply hx
    have hd := mem_closedBall.mp ht.2
    exact mem_ball.mpr (hd.trans_lt (by linarith))
  have hmass (R : ℝ) (hR : 0<R) : 0<(nu.map Subtype.val).real (ball c R) :=
    actual_original_infinity_harmonic_measure_ball_pos hE hmin hU hk hden nu hnu hc hR
  have hnearBound : (∫x,g0 x∂mu p)≤C0*M := by
    have ht := hnear c hc y hy (by linarith) g0 (fun x => (hg0range x).1) hg0s
    calc
      (∫x,g0 x∂mu p)≤C0/(nu.map Subtype.val).real (ball c (32*y))*(∫x,g0 x∂nu) := ht
      _≤C0/(nu.map Subtype.val).real (ball c (32*y))*(M*(nu.map Subtype.val).real (ball c (32*y))) :=
        mul_le_mul_of_nonneg_left hg0av (div_nonneg hC0 (hmass _ (by positivity)).le)
      _=C0*M := by field_simp [(hmass (32*y) (by positivity)).ne']
  have hgs (j : ℕ) (x : compactSpectrum E)
      (hx : x.val∉annularCarrier (compactSpectrum E) c (16*r j) 32) : g j x=0 := by
    change carrierAnnularCutoff (compactSpectrum E) c (r j) x*f x=0
    rw [carrierAnnularCutoff_support (hr j) x hx]
    ring
  have hAnnBound (j : ℕ) (hj : j<N) : (∫x,g j x∂mu p)≤C1*M*q^j := by
    have hR : 0<16*r j := by positivity
    have hR2 : 16*r j≤2 := by
      have hs := hsmall j hj
      dsimp only [r]
      nlinarith
    have hdiv : ((16*r j)/64)/(8:ℝ)^j=2*y := by
      dsimp only [r]
      field_simp [pow_ne_zero j (by norm_num : (8:ℝ)≠0)]
      <;> ring
    have htest := hann c hc (16*r j) hR hR2 (g j) (fun x => (hgrange j x).1) (hgs j) j p
      (by rw [hdiv,hp];linarith)
    have hav : (∫x,g j x∂nu)≤M*(nu.map Subtype.val).real (ball c (2*(16*r j))) := by
      apply (continuous_carrier_supported_integral_le hK.isClosed nu f (g j) (fun x => (hgrange j x).2) ?_).trans
        (havg _ (by positivity))
      intro x hx
      apply hgs j x
      intro ht
      apply hx
      have hd : |x.val-c|≤16*r j := ht.2.2
      simpa only [mem_ball,Real.dist_eq] using! hd.trans_lt (by linarith)
    have hm := hmass (2*(16*r j)) (by positivity)
    calc
      (∫x,g j x∂mu p)≤(C1/(nu.map Subtype.val).real (ball c (2*(16*r j)))*(∫x,g j x∂nu))*q^j := htest
      _≤(C1/(nu.map Subtype.val).real (ball c (2*(16*r j)))*(M*(nu.map Subtype.val).real (ball c (2*(16*r j)))))*q^j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hav (div_nonneg hC1 hm.le)) (pow_nonneg hq.1.le j)
      _=C1*M*q^j := by
        calc
          (C1/(nu.map Subtype.val).real (ball c (2*(16*r j)))*(M*(nu.map Subtype.val).real (ball c (2*(16*r j)))))*q^j=
            ((C1/(nu.map Subtype.val).real (ball c (2*(16*r j))))*(nu.map Subtype.val).real (ball c (2*(16*r j))))*M*q^j := by ring
          _=C1*M*q^j := by rw [div_mul_cancel₀ _ hm.ne']
  have hgts (x : compactSpectrum E) (hx : x.val∉annularCarrier (compactSpectrum E) c 2 32) : gt x=0 := by
    have hrN : (1:ℝ)/8≤r N := by dsimp only [r];nlinarith
    change (1-carrierRadialCutoff (compactSpectrum E) c (r N) x)*f x=0
    rw [carrierRadialCutoff_tail_support hK01 hc hrN x hx]
    ring
  have htailBound : (∫x,gt x∂mu p)≤C1*M := by
    have htest := hann c hc 2 (by norm_num) le_rfl gt (fun x => (hgtrange x).1) hgts 0 p
      (by rw [hp];norm_num;linarith)
    have hav : (∫x,gt x∂nu)≤M*(nu.map Subtype.val).real (ball c 4) := by
      apply (continuous_carrier_supported_integral_le hK.isClosed nu f gt (fun x => (hgtrange x).2) ?_).trans
        (havg 4 (by norm_num))
      intro x hx
      apply hgts x
      intro ht
      apply hx
      have hd : |x.val-c|≤2 := ht.2.2
      simpa only [mem_ball,Real.dist_eq] using! hd.trans_lt (by norm_num : (2:ℝ)<4)
    have hm := hmass 4 (by norm_num)
    have ht : (∫x,gt x∂mu p)≤C1/(nu.map Subtype.val).real (ball c 4)*(∫x,gt x∂nu) := by
      simpa only [pow_zero,mul_one,show (2:ℝ)*2=4 by norm_num] using! htest
    calc
      (∫x,gt x∂mu p)≤C1/(nu.map Subtype.val).real (ball c 4)*(∫x,gt x∂nu) := ht
      _≤C1/(nu.map Subtype.val).real (ball c 4)*(M*(nu.map Subtype.val).real (ball c 4)) :=
        mul_le_mul_of_nonneg_left hav (div_nonneg hC1 hm.le)
      _=C1*M := by field_simp [hm.ne']
  have hpartition (x : compactSpectrum E) : f x=g0 x+(∑j∈Finset.range N,g j x)+gt x := by
    have hs := carrierAnnularCutoff_sum (compactSpectrum E) c (8*y) N x
    have hs' : (∑j∈Finset.range N,g j x)=
        (carrierRadialCutoff (compactSpectrum E) c (r N) x-carrierRadialCutoff (compactSpectrum E) c (8*y) x)*f x := by
      dsimp only [g,r]
      simp only [ContinuousMap.mul_apply,←Finset.sum_mul,hs]
    rw [hs']
    change f x=carrierRadialCutoff (compactSpectrum E) c (8*y) x*f x+
      (carrierRadialCutoff (compactSpectrum E) c (r N) x-carrierRadialCutoff (compactSpectrum E) c (8*y) x)*f x+
      (1-carrierRadialCutoff (compactSpectrum E) c (r N) x)*f x
    ring
  have hsum : (∑j∈Finset.range N,(∫x,g j x∂mu p))≤C1*M*(1/(1-q)) := by
    calc
      (∑j∈Finset.range N,(∫x,g j x∂mu p))≤∑j∈Finset.range N,C1*M*q^j :=
        Finset.sum_le_sum (fun j hj => hAnnBound j (Finset.mem_range.mp hj))
      _=C1*M*(∑j∈Finset.range N,q^j) := by rw [Finset.mul_sum]
      _≤C1*M*(1/(1-q)) :=
        mul_le_mul_of_nonneg_left (finite_geometric_sum_le hq.1.le hq.2 N) (mul_nonneg hC1 hM)
  have hsumI := integrable_finsetSum (Finset.range N) (fun j _ => hgi j)
  have hsumIntegral : (∫x,g0 x+(∑j∈Finset.range N,g j x)∂mu p)=
      (∫x,g0 x∂mu p)+(∑j∈Finset.range N,(∫x,g j x∂mu p)) := by
    calc
      (∫x,g0 x+(∑j∈Finset.range N,g j x)∂mu p)=
          (∫x,g0 x∂mu p)+(∫x,(∑j∈Finset.range N,g j x)∂mu p) := by
        simpa only [Pi.add_apply] using! integral_add hg0i hsumI
      _=(∫x,g0 x∂mu p)+(∑j∈Finset.range N,(∫x,g j x∂mu p)) := by
        rw [integral_finsetSum _ (fun j _ => hgi j)]
  calc
    (∫x,f x∂mu p)=(∫x,g0 x∂mu p)+(∑j∈Finset.range N,(∫x,g j x∂mu p))+(∫x,gt x∂mu p) := by
      rw [integral_congr_ae (Eventually.of_forall hpartition)]
      calc
        (∫x,g0 x+(∑j∈Finset.range N,g j x)+gt x∂mu p)=
            (∫x,g0 x+(∑j∈Finset.range N,g j x)∂mu p)+(∫x,gt x∂mu p) := by
          simpa only [Pi.add_apply] using! integral_add (hg0i.add hsumI) hgti
        _=_ := by rw [hsumIntegral]
    _≤C0*M+C1*M*(1/(1-q))+C1*M := add_le_add (add_le_add hnearBound hsum) htailBound
    _=(C0+C1/(1-q)+C1)*M := by ring

#print axioms actual_original_vertical_integral_le_carrier_averages

end Cantor.InverseSpectral.DirectCauchy
