module

public import Cantor.InverseSpectral.InfiniteAbel.ActualKernelRatioSlit
public import Cantor.InverseSpectral.InfiniteAbel.KelvinSlitFilters
public import Cantor.InverseSpectral.InfiniteAbel.EvaluationNodeDomain
public import Cantor.InverseSpectral.InfiniteAbel.SlitGluing
public import Cantor.InverseSpectral.InfiniteAbel.KernelModulusLimit.TwoSidedTrace

/-! # Constructed actual evaluation differential away from the divisor nodes

Equal literal Abel characters, the proved exact half-jumps and actual
reciprocal filters give matching full limits of the source expression.
The genuine dense-locus extension and real-axis removability theorem
then construct a holomorphic function on the actual node-removed
spectral domain. Its values agree on the entire original source domain,
including the exterior real axis. Node removal remains a separate step.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter Metric MeasureTheory Set TauCeti UpperHalfPlane
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem evaluationSource_matching_real_limits
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    (theta psi : Divisors ℕ) (nu : Measure ℝ) [IsFiniteMeasure nu]
    (hs : nu (compactSpectrum E)ᶜ=0)
    (heq : d.originalAbelMap hE hmin hU theta=d.originalAbelMap hE hmin hU psi)
    {r : ℝ} (hr : (r : ℂ)∈d.evaluationNodeDomain theta psi) :
    ∃a : ℂ,
      Tendsto (d.evaluationSource hE hmin hU theta psi nu) (𝓝[upperHalfPlaneSet] (r : ℂ)) (𝓝 a) ∧
      Tendsto (d.evaluationSource hE hmin hU theta psi nu) (𝓝[{z : ℂ|z.im<0}] (r : ℂ)) (𝓝 a) := by
  have hr0 : r≠0 := by
    intro h
    apply hr.1
    rw [h]
    exact ⟨by simp,Or.inl rfl⟩
  have hrC : (r : ℂ)≠0 := ofReal_ne_zero.mpr hr0
  let x : ℝ := spectralDecompactification r
  have hTr : kelvinCoordinate (r : ℂ)=(x : ℂ) := by
    simp only [x,kelvinCoordinate,spectralDecompactification,ofReal_sub,ofReal_inv,ofReal_one]
  have hxE : x∉E := by
    intro h
    apply hr.1
    apply (mem_compactCarrier_iff_kelvinCoordinate hrC).mpr
    rw [hTr]
    exact ⟨by simp,h⟩
  by_cases hxneg : x<0
  · have hsrc : (r : ℂ)∈evaluationSourceDomain := by
      refine ⟨hrC,?_⟩
      rw [hTr]
      exact fun h=>(not_le_of_gt hxneg) h.2
    have hc := (d.analyticOnNhd_evaluationSource hE hmin hU hgap theta psi nu hs _ hsrc).continuousAt.tendsto
    exact ⟨_,hc.mono_left nhdsWithin_le_nhds,hc.mono_left nhdsWithin_le_nhds⟩
  · obtain ⟨g,hg⟩ := ComplementaryGap.exists_gap_of_not_mem hE hmin.1 hU (le_of_not_gt hxneg) hxE
    let k : ℕ := d.enumeration.symm g
    have hk : d.enumeration k=g := d.enumeration.apply_symm_apply g
    have hx : x∈(d.enumeration k).carrier := hk.symm ▸ hg
    have hinj : Function.Injective kelvinCoordinate := by
      intro a b h
      exact inv_injective (sub_left_injective h)
    have htheta : gapNode (d.enumeration k).left (d.enumeration k).right (theta k)≠x := by
      intro h
      apply hr.2
      refine Or.inl ⟨k,?_⟩
      apply hinj
      change kelvinCoordinate (spectralCompactification _ : ℂ)=kelvinCoordinate (r : ℂ)
      rw [kelvinCoordinate_compactification,h,hTr]
    have hpsi : gapNode (d.enumeration k).left (d.enumeration k).right (psi k)≠x := by
      intro h
      apply hr.2
      refine Or.inr ⟨k,?_⟩
      apply hinj
      change kelvinCoordinate (spectralCompactification _ : ℂ)=kelvinCoordinate (r : ℂ)
      rw [kelvinCoordinate_compactification,h,hTr]
    obtain ⟨v,hv,hplus,hminus⟩ := d.exists_actual_kernel_ratio_matching_slit_limits hE hmin hU hmu hgap
      theta psi k hx htheta hpsi (congrFun heq.symm k)
    have hratioU := hminus.comp (kelvin_upper_slit_tendsto_lower hr0)
    have hratioD := hplus.comp (kelvin_lower_slit_tendsto_upper hr0)
    have hCTon := (differentiableOn_cauchy_of_closed_carrier_support (isClosed_compactSpectrum hE hmin) nu hs).analyticOnNhd
      (isClosed_realCarrier (isClosed_compactSpectrum hE hmin)).isOpen_compl
    have hCT := (hCTon (r : ℂ) hr.1).continuousAt.tendsto
    refine ⟨(v/d.sourceKernelBranch hE hmin hU psi (-1)-
      (d.sourceKernelBranch hE hmin hU theta (-1))⁻¹)*resolventTransform nu (r : ℂ),?_,?_⟩
    · have h := ((hratioU.div_const (d.sourceKernelBranch hE hmin hU psi (-1))).sub_const
        ((d.sourceKernelBranch hE hmin hU theta (-1))⁻¹)).mul (hCT.mono_left nhdsWithin_le_nhds)
      convert! h using 1
      funext z
      simp only [Function.comp_def,div_div,evaluationSource]
    · have h := ((hratioD.div_const (d.sourceKernelBranch hE hmin hU psi (-1))).sub_const
        ((d.sourceKernelBranch hE hmin hU theta (-1))⁻¹)).mul (hCT.mono_left nhdsWithin_le_nhds)
      convert! h using 1
      funext z
      simp only [Function.comp_def,div_div,evaluationSource]

theorem exists_actual_evaluation_gluing_off_nodes
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    (theta psi : Divisors ℕ) (nu : Measure ℝ) [IsFiniteMeasure nu]
    (hs : nu (compactSpectrum E)ᶜ=0)
    (heq : d.originalAbelMap hE hmin hU theta=d.originalAbelMap hE hmin hU psi) :
    ∃F : ℂ→ℂ,AnalyticOnNhd ℂ F (d.evaluationNodeDomain theta psi) ∧
      EqOn F (d.evaluationSource hE hmin hU theta psi nu) evaluationSourceDomain := by
  have ho := d.isOpen_evaluationNodeDomain hE hmin hU theta psi
  have hsource := d.analyticOnNhd_evaluationSource hE hmin hU hgap theta psi nu hs
  have hnonreal : d.evaluationNodeDomain theta psi∩{z : ℂ|z.im≠0}⊆evaluationSourceDomain := by
    intro w hw
    exact ⟨fun h=>hw.2 (by rw [h,zero_im]),kelvinCoordinate_not_mem_ray_of_im_ne_zero hw.2⟩
  obtain ⟨F,hF,hFnr,hFc⟩ := exists_analytic_slit_gluing ho (hsource.mono hnonreal)
    (fun r hr=>d.evaluationSource_matching_real_limits hE hmin hU hmu hgap theta psi nu hs heq hr)
  exact ⟨F,hF,fun w hw=>hFc w (d.evaluationSourceDomain_subset_nodeDomain hmin theta psi hw)
    (hsource w hw).continuousAt⟩

#print axioms evaluationSource_matching_real_limits
#print axioms exists_actual_evaluation_gluing_off_nodes

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
