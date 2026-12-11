module

public import Cantor.InverseSpectral.InfiniteAbel.RationalSlitLimits.CompactFactor
public import Cantor.InverseSpectral.InfiniteAbel.SourceKernelConjugation

/-! # A genuine nonzero analytic physical Cauchy quotient at a gap point

Nonvanishing comes from the proved real node factorization. The exact
nonreal exponential identity uses the actual probability products and
the original nonzero Cauchy transform. Neither a local continuation nor
a nonzero ratio is assumed as extra data.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex MeasureTheory

def physicalDivisorCauchyRatio (nuTheta nuPsi : Measure ℝ) (z : ℂ) : ℂ :=
  resolventTransform nuPsi ((z+1)⁻¹)/resolventTransform nuTheta ((z+1)⁻¹)

theorem physicalDivisorCauchyRatio_im_real (nuTheta nuPsi : Measure ℝ)
    [IsFiniteMeasure nuTheta] [IsFiniteMeasure nuPsi] (r : ℝ) :
    (physicalDivisorCauchyRatio nuTheta nuPsi (r:ℂ)).im=0 := by
  have hq : ((r:ℂ)+1)⁻¹=((r+1)⁻¹:ℝ) := by simp only [Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one]
  rw [physicalDivisorCauchyRatio,hq,
    real_resolventTransform_eq_ofReal_re nuPsi ((r+1)⁻¹),
    real_resolventTransform_eq_ofReal_re nuTheta ((r+1)⁻¹),
    ←Complex.ofReal_div,Complex.ofReal_im]

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem physicalDivisorCauchyRatio_analyticAt_ne_zero
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) (theta psi : Divisors ℕ)
    (nuTheta nuPsi : ProbabilityMeasure ℝ)
    (hsTheta : (nuTheta:Measure ℝ) (compactSpectrum E)ᶜ=0)
    (hsPsi : (nuPsi:Measure ℝ) (compactSpectrum E)ᶜ=0)
    (hpTheta : ∀z : ℂ,z.im≠0 → resolventTransform (nuTheta:Measure ℝ) z=
      (∏'j,(z-(d.compactDivisorNode theta j:ℂ))/(z-(d.compactGreenReference hE hmin hU j:ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z)
    (hpPsi : ∀z : ℂ,z.im≠0 → resolventTransform (nuPsi:Measure ℝ) z=
      (∏'j,(z-(d.compactDivisorNode psi j:ℂ))/(z-(d.compactGreenReference hE hmin hU j:ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z)
    (k : ℕ) {r : ℝ} (hr : r∈(d.enumeration k).carrier)
    (hrTheta : r≠gapNode (d.enumeration k).left (d.enumeration k).right (theta k))
    (hrPsi : r≠gapNode (d.enumeration k).left (d.enumeration k).right (psi k)) :
    AnalyticAt ℂ (physicalDivisorCauchyRatio (nuTheta:Measure ℝ) (nuPsi:Measure ℝ)) (r:ℂ) ∧
      physicalDivisorCauchyRatio (nuTheta:Measure ℝ) (nuPsi:Measure ℝ) (r:ℂ)≠0 := by
  have hK := isClosed_compactSpectrum hE hmin
  have hqO : (spectralCompactification r:ℂ)∈(realCarrier (compactSpectrum E))ᶜ := by
    intro h
    exact Set.disjoint_left.mp (compactified_gap_disjoint hmin (d.enumeration k)) h.2
      (mem_compactified_gap hmin (d.enumeration k) hr)
  have hqEq : ((r:ℂ)+1)⁻¹=(spectralCompactification r:ℂ) := by
    simp only [spectralCompactification,ofReal_inv,ofReal_add,ofReal_one]
  have hr0 : 0≤r := (hmin.2 (d.enumeration k).left_mem).trans hr.1.le
  have hr1 : (r:ℂ)+1≠0 := by exact_mod_cast (by linarith : r+1≠0)
  have hmap : AnalyticAt ℂ (fun z : ℂ => (z+1)⁻¹) (r:ℂ) :=
    ((analyticAt_id : AnalyticAt ℂ (fun z : ℂ => z) (r:ℂ)).add analyticAt_const).inv hr1
  have hTheta := ((differentiableOn_cauchy_of_closed_carrier_support hK (nuTheta:Measure ℝ) hsTheta).analyticOnNhd
    (isClosed_realCarrier hK).isOpen_compl) _ hqO
  have hPsi := ((differentiableOn_cauchy_of_closed_carrier_support hK (nuPsi:Measure ℝ) hsPsi).analyticOnNhd
    (isClosed_realCarrier hK).isOpen_compl) _ hqO
  have hnTheta := d.compact_divisor_cauchy_ne_zero_at_gap hE hmin hU hmu hgap theta nuTheta hsTheta hpTheta k hr hrTheta
  have hnPsi := d.compact_divisor_cauchy_ne_zero_at_gap hE hmin hU hmu hgap psi nuPsi hsPsi hpPsi k hr hrPsi
  rw [←hqEq] at hTheta hPsi hnTheta hnPsi
  exact ⟨(hPsi.comp (f:=fun z : ℂ => (z+1)⁻¹) hmap).div
    (hTheta.comp (f:=fun z : ℂ => (z+1)⁻¹) hmap) hnTheta,div_ne_zero hnPsi hnTheta⟩

theorem exp_rationalLogRatio_eq_physicalCauchyRatio
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E => g.width)) (theta psi : Divisors ℕ)
    (nuTheta nuPsi : ProbabilityMeasure ℝ)
    (hsTheta : (nuTheta:Measure ℝ) (compactSpectrum E)ᶜ=0)
    (hsPsi : (nuPsi:Measure ℝ) (compactSpectrum E)ᶜ=0)
    (hpTheta : ∀z : ℂ,z.im≠0 → resolventTransform (nuTheta:Measure ℝ) z=
      (∏'j,(z-(d.compactDivisorNode theta j:ℂ))/(z-(d.compactGreenReference hE hmin hU j:ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z)
    (hpPsi : ∀z : ℂ,z.im≠0 → resolventTransform (nuPsi:Measure ℝ) z=
      (∏'j,(z-(d.compactDivisorNode psi j:ℂ))/(z-(d.compactGreenReference hE hmin hU j:ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z)
    {z : ℂ} (hz : z.im≠0) :
    Complex.exp (d.greenRationalLog hE hmin hU psi z-d.greenRationalLog hE hmin hU theta z)=
      physicalDivisorCauchyRatio (nuTheta:Measure ℝ) (nuPsi:Measure ℝ) z := by
  letI : IsProbabilityMeasure mu := hmu.1
  letI : IsProbabilityMeasure (compactCauchyMeasure mu) := ⟨by rw [compactCauchyMeasure_univ];simp⟩
  let w : ℂ := (z+1)⁻¹
  have hz1 : z+1≠0 := by
    intro heq
    have him := congrArg Complex.im heq
    exact hz (by simpa only [add_im,one_im,add_zero,zero_im] using him)
  have hw0 : w≠0 := inv_ne_zero hz1
  have hTw : kelvinCoordinate w=z := by simp only [w,kelvinCoordinate,inv_inv,add_sub_cancel_right]
  have hwD : w∈evaluationSourceDomain := ⟨hw0,by rw [hTw];exact fun h => hz h.1⟩
  have hwim : w.im≠0 := by
    intro hwim
    have ht := congrArg Complex.im hTw
    simp only [kelvinCoordinate,sub_im,one_im,sub_zero,inv_im,hwim,neg_zero,zero_div] at ht
    exact hz ht.symm
  have hMne : compactCauchyMeasure mu≠0 := Measure.measure_univ_pos.mp (by simp)
  have hCTne := resolventTransform_ne_zero_of_im_ne_zero hMne hwim
  have ht := d.divisor_cauchy_eq_greenRationalProduct_on_source hE hmin hU hgap theta mu
    (nuTheta:Measure ℝ) hsTheta hpTheta hwD
  have hp := d.divisor_cauchy_eq_greenRationalProduct_on_source hE hmin hU hgap psi mu
    (nuPsi:Measure ℝ) hsPsi hpPsi hwD
  rw [hTw] at ht hp
  change _=resolventTransform (nuPsi:Measure ℝ) w/resolventTransform (nuTheta:Measure ℝ) w
  rw [hp,ht,Complex.exp_sub]
  change _= (Complex.exp (d.greenRationalLog hE hmin hU psi z)*resolventTransform (compactCauchyMeasure mu) w)/
    (Complex.exp (d.greenRationalLog hE hmin hU theta z)*resolventTransform (compactCauchyMeasure mu) w)
  field_simp [Complex.exp_ne_zero,hCTne]

#print axioms Cantor.InverseSpectral.InfiniteAbel.physicalDivisorCauchyRatio_im_real
#print axioms physicalDivisorCauchyRatio_analyticAt_ne_zero
#print axioms exp_rationalLogRatio_eq_physicalCauchyRatio

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
