module

public import Cantor.InverseSpectral.DirectCauchy.AnnularCoefficient
public import Cantor.InverseSpectral.DirectCauchy.CarrierDataExtension
public import Cantor.InverseSpectral.DirectCauchy.OriginalHarmonicDensity
public import Cantor.InverseSpectral.DirectCauchy.OriginalHarmonicLocalSets
public import Cantor.InverseSpectral.DirectCauchy.OriginalHarmonicBallPositive
public import Cantor.InverseSpectral.DirectCauchy.SupportedDirichletDecay

/-! # Original hypotheses give geometric decay of actual annular Dirichlet tests

The genuine harmonic measure density and local set comparison give an
initial annular integral bound. An actual nonnegative Dirichlet extension
has zero carrier trace near the centre, so the proved homogeneous capacity
contraction supplies a geometric factor. All analytic premises are derived
from the original spectral-set hypotheses; the result concerns the literal
point harmonic-measure integral.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

theorem actual_original_annular_test_geometric_decay {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (nu : Measure (compactSpectrum E)) (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    (mu : ℂ→Measure (compactSpectrum E))
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p)) :
    ∃C q : ℝ,0≤C ∧ q∈Ioo 0 1 ∧
      ∀c∈compactSpectrum E,∀R : ℝ,0<R → R≤2 →
      ∀f : C(compactSpectrum E,ℝ),(∀x,0≤f x) →
      (∀x : compactSpectrum E,x.val∉annularCarrier (compactSpectrum E) c R 32 → f x=0) →
      ∀n : ℕ,∀p : ℂ,‖p-(c:ℂ)‖≤(R/64)/(8:ℝ)^n →
        (∫x,f x∂mu p)≤
          (C/(nu.map Subtype.val).real (ball c (2*R))*(∫x,f x∂nu))*q^n := by
  let kap : ℝ := min kappa 1
  have hkap : 0<kap := lt_min hk zero_lt_one
  have hkap1 : kap≤1 := min_le_right _ _
  have hd : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kap*r)≤volume (E∩Ioo (x-r) (x+r)) := by
    intro x hx r hr
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)).trans
      (hden x hx r hr)
  let eta : ℝ := kap^2/100
  have heta : 0<eta := by dsimp only [eta];positivity
  have heta1 : eta≤1 := by
    have hsq := mul_le_mul hkap1 hkap1 hkap.le zero_le_one
    dsimp only [eta]
    nlinarith [hsq]
  have hK := isCompact_compactSpectrum hE hmin
  have hK01 := compactSpectrum_subset_unit_interval hmin
  letI : CompactSpace (compactSpectrum E) := isCompact_iff_compactSpace.mp hK
  letI : IsProbabilityMeasure nu := hnu.1
  have hmuR (p : ℂ) : IsProbabilityMeasure ((mu p).map Subtype.val) := by
    letI : IsProbabilityMeasure (mu p) := (hmu p).1
    infer_instance
  have hdK : ∀a∈compactSpectrum E,∀r : ℝ,0<r → r≤1 →
      eta*r≤volume.real (compactSpectrum E∩ball a r) := by
    intro a ha r hr hr1
    have ht := compactSpectrum_density hE hmin hkap hkap1 hd ha hr hr1
    have ht' := ENNReal.toReal_mono
      (measure_ne_top_of_subset inter_subset_left hK.measure_lt_top.ne) ht
    rw [ENNReal.toReal_ofReal (by positivity)] at ht'
    simpa only [Real.ball_eq_Ioo,Measure.real] using! ht'
  obtain ⟨_,w,wp,A,hA,hwm,hwi,hw0,hwK,hrepr,hA1,hwp,hwlp⟩ :=
    actual_original_harmonic_measure_density hE hmin hU hk hden nu hnu
  obtain ⟨B,hB,hratio⟩ :=
    actual_original_harmonic_measure_physical_local_set_comparison hE hmin hU hk hden nu hnu mu hmu
  let C : ℝ := annularIntegralConstant A eta B 32
  let q : ℝ := 1-Real.log 2/densityBarrierDenominator eta
  have hC : 0≤C := annularIntegralConstant_nonneg hA.le heta (zero_le_one.trans hB) (by norm_num)
  refine ⟨C,q,hC,densityBarrier_contraction_mem_Ioo heta heta1,?_⟩
  intro c hc R hR hR2 f hf hfs n p hp
  obtain ⟨W,hW0⟩ := actual_original_positive_dirichlet_solutions hE hmin hU hk hden f hf
  let g : ℝ→ℝ := zeroExtendCarrierData f
  have hgn : Integrable g (nu.map Subtype.val) := integrable_zeroExtendCarrierData_map hK.isClosed nu f
  have hg0 : ∀t,0≤g t := zeroExtendCarrierData_nonneg hf
  have hgs : ∀t∉annularCarrier (compactSpectrum E) c R 32,g t=0 := by
    intro t ht
    by_cases htK : t∈compactSpectrum E
    · simpa only [g,zeroExtendCarrierData,dif_pos htK] using! hfs ⟨t,htK⟩ ht
    · simp only [g,zeroExtendCarrierData,dif_neg htK]
  have houter : 0<(nu.map Subtype.val).real (ball c (2*R)) :=
    actual_original_infinity_harmonic_measure_ball_pos hE hmin hU hk hden nu hnu hc (by positivity)
  let L : ℝ := C/(nu.map Subtype.val).real (ball c (2*R))*(∫x,f x∂nu)
  have hL : 0≤L := mul_nonneg (div_nonneg hC houter.le) (integral_nonneg hf)
  have hbound : ∀z : ℂ,‖z-(c:ℂ)‖≤R/64 → W.extension z≤L := by
    intro z hz
    letI : IsProbabilityMeasure (mu z) := (hmu z).1
    have hgm : Integrable g ((mu z).map Subtype.val) :=
      integrable_zeroExtendCarrierData_map hK.isClosed (mu z) f
    have ht := annular_unit_carrier_integral_bound hK hK01 (by simp [compactSpectrum])
      hwm hwi.locallyIntegrable hw0 hwK hA heta (zero_le_one.trans hB) hA1 hdK
      (nu.map Subtype.val) hrepr (fun z => (mu z).map Subtype.val) hmuR hratio hc hR hR2
      (by norm_num : (1:ℝ)≤32) houter hgn hg0 hgs (by convert hz using 1 <;> norm_num) hgm
    rw [annular_integral_coefficient_identity hR heta (by norm_num : (0:ℝ)<32),
      integral_zeroExtendCarrierData_map hK.isClosed (mu z) f,
      integral_zeroExtendCarrierData_map hK.isClosed nu f] at ht
    rw [(hmu z).2.2 f W] at ht
    exact ht
  have hzero : ∀z∈realCarrier (compactSpectrum E),‖z-(c:ℂ)‖≤R/64 → W.extension z=0 := by
    intro z hzin hdist
    have hzr : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hzin.1])
    rw [hzr,W.trace ⟨z.re,hzin.2⟩]
    apply hfs
    intro hzann
    have hlow : R/32≤|z.re-c| := hzann.2.1
    rw [hzr,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hdist
    linarith
  have hdecay := dirichlet_local_zero_geometric_decay hK.isClosed (by positivity : 0<R/64)
    heta heta1
    (fun r hr hrR => compactSpectrum_density hE hmin hkap hkap1 hd hc hr (by linarith))
    W.continuous W.harmonic hW0 hzero hL hbound n p hp
  rw [(hmu p).2.2 f W]
  exact hdecay

#print axioms actual_original_annular_test_geometric_decay

end Cantor.InverseSpectral.DirectCauchy
