module

public import Cantor.InverseSpectral.InfiniteAbel.KernelBoundaryModulus.ActualModulus

/-! # Exact recovery of the supplied divisor measure from boundary moduli

Strict positivity of the actual base density transfers equality of L2
boundary moduli to Lebesgue almost everywhere on the carrier. The same
supplied divisor measures are then recovered from their proved RN
representations. Neither measure is replaced by a newly chosen witness.

The measure-theoretic steps reuse Mathlib's actual withDensity AE and
uniqueness theorems, and `MemLp.toLp_eq_toLp_iff` for genuine L2 classes.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Set TauCeti
open scoped Topology ENNReal

theorem ae_restrict_of_positive_density_ae {K : Set ℝ}
    {mu : Measure ℝ} {w : ℝ→ℝ} (hwM : Measurable w)
    (hrepr : volume.withDensity (fun t=>ENNReal.ofReal (w t))=mu)
    (hwpos : ∀ᵐt∂volume.restrict K,0<w t) {P : ℝ→Prop}
    (hP : ∀ᵐt∂mu,P t) : ∀ᵐt∂volume.restrict K,P t := by
  rw [←hrepr] at hP
  have hP' := (ae_withDensity_iff hwM.ennreal_ofReal).mp hP
  filter_upwards [ae_restrict_of_ae hP',hwpos] with t ht htw
  exact ht (ne_of_gt (ENNReal.ofReal_pos.mpr htw))

theorem measure_eq_of_equal_density_moduli {K : Set ℝ} (hK : MeasurableSet K)
    {mu nu xi : Measure ℝ} [IsFiniteMeasure nu] [IsFiniteMeasure xi]
    {w : ℝ→ℝ} {f g : ℝ→ℂ} (hwM : Measurable w)
    (hrepr : volume.withDensity (fun t=>ENNReal.ofReal (w t))=mu)
    (hwpos : ∀ᵐt∂volume.restrict K,0<w t)
    (hnuK : ∀ᵐt∂nu,t∈K) (hxiK : ∀ᵐt∂xi,t∈K)
    (hnu : nu=cauchyACPart nu) (hxi : xi=cauchyACPart xi)
    (hf : ∀ᵐt∂volume.restrict K,‖f t‖^2=cauchyRNDensity nu t/w t)
    (hg : ∀ᵐt∂volume.restrict K,‖g t‖^2=cauchyRNDensity xi t/w t)
    (hfg : ∀ᵐt∂mu,‖f t‖=‖g t‖) : nu=xi := by
  have hnorm := ae_restrict_of_positive_density_ae hwM hrepr hwpos hfg
  have hRNK : ∀ᵐt∂volume.restrict K,cauchyRNDensity nu t=cauchyRNDensity xi t := by
    filter_upwards [hf,hg,hnorm,hwpos] with t htf htg htn htw
    exact (div_left_inj₀ htw.ne').mp ((htf.symm.trans (congrArg (fun r : ℝ=>r^2) htn)).trans htg)
  have hRN : cauchyRNDensity nu=ᵐ[volume] cauchyRNDensity xi := by
    filter_upwards [(ae_restrict_iff' hK).mp hRNK,
      cauchyRNDensity_zero_off_support nu hnuK,
      cauchyRNDensity_zero_off_support xi hxiK] with t ht hn hx
    by_cases htK : t∈K
    · exact ht htK
    · rw [hn htK,hx htK]
  rw [hnu,hxi]
  exact withDensity_congr_ae (hRN.fun_comp ENNReal.ofReal)

theorem measure_eq_of_equal_toLp_density_moduli {K : Set ℝ} (hK : MeasurableSet K)
    {mu nu xi : Measure ℝ} [IsFiniteMeasure nu] [IsFiniteMeasure xi]
    {w : ℝ→ℝ} {f g : ℝ→ℂ} (hwM : Measurable w)
    (hrepr : volume.withDensity (fun t=>ENNReal.ofReal (w t))=mu)
    (hwpos : ∀ᵐt∂volume.restrict K,0<w t)
    (hnuK : ∀ᵐt∂nu,t∈K) (hxiK : ∀ᵐt∂xi,t∈K)
    (hnu : nu=cauchyACPart nu) (hxi : xi=cauchyACPart xi)
    (hfmod : ∀ᵐt∂volume.restrict K,‖f t‖^2=cauchyRNDensity nu t/w t)
    (hgmod : ∀ᵐt∂volume.restrict K,‖g t‖^2=cauchyRNDensity xi t/w t)
    (hf : MemLp f 2 mu) (hg : MemLp g 2 mu)
    (heq : hf.toLp f=hg.toLp g) : nu=xi := by
  exact measure_eq_of_equal_density_moduli hK hwM hrepr hwpos hnuK hxiK hnu hxi
    hfmod hgmod (((MemLp.toLp_eq_toLp_iff hf hg).mp heq).fun_comp norm)

theorem ae_eq_of_nonnegative_density_representations {mu : Measure ℝ}
    {w v : ℝ→ℝ} (hwM : Measurable w) (hvM : Measurable v)
    (hw0 : ∀t,0≤w t) (hv0 : ∀t,0≤v t)
    (hw : volume.withDensity (fun t=>ENNReal.ofReal (w t))=mu)
    (hv : volume.withDensity (fun t=>ENNReal.ofReal (v t))=mu) : w=ᵐ[volume] v := by
  have heq := (withDensity_eq_iff_of_sigmaFinite hwM.ennreal_ofReal.aemeasurable
    hvM.ennreal_ofReal.aemeasurable).mp (hw.trans hv.symm)
  filter_upwards [heq] with t ht
  simpa only [ENNReal.toReal_ofReal (hw0 t),ENNReal.toReal_ofReal (hv0 t)] using
    congrArg ENNReal.toReal ht

theorem measure_eq_of_equal_toLp_moduli_two_densities {K : Set ℝ} (hK : MeasurableSet K)
    {mu nu xi : Measure ℝ} [IsFiniteMeasure nu] [IsFiniteMeasure xi]
    {w v : ℝ→ℝ} {f g : ℝ→ℂ} (hwM : Measurable w) (hvM : Measurable v)
    (hw0 : ∀t,0≤w t) (hv0 : ∀t,0≤v t)
    (hwrepr : volume.withDensity (fun t=>ENNReal.ofReal (w t))=mu)
    (hvrepr : volume.withDensity (fun t=>ENNReal.ofReal (v t))=mu)
    (hwpos : ∀ᵐt∂volume.restrict K,0<w t)
    (hnuK : ∀ᵐt∂nu,t∈K) (hxiK : ∀ᵐt∂xi,t∈K)
    (hnu : nu=cauchyACPart nu) (hxi : xi=cauchyACPart xi)
    (hfmod : ∀ᵐt∂volume.restrict K,‖f t‖^2=cauchyRNDensity nu t/w t)
    (hgmod : ∀ᵐt∂volume.restrict K,‖g t‖^2=cauchyRNDensity xi t/v t)
    (hf : MemLp f 2 mu) (hg : MemLp g 2 mu)
    (heq : hf.toLp f=hg.toLp g) : nu=xi := by
  have hwv := ae_eq_of_nonnegative_density_representations hwM hvM hw0 hv0 hwrepr hvrepr
  have hgmod' : ∀ᵐt∂volume.restrict K,‖g t‖^2=cauchyRNDensity xi t/w t := by
    filter_upwards [hgmod,ae_restrict_of_ae hwv] with t ht htw
    simpa only [htw] using ht
  exact measure_eq_of_equal_toLp_density_moduli hK hwM hwrepr hwpos hnuK hxiK hnu hxi
    hfmod hgmod' hf hg heq

#print axioms ae_restrict_of_positive_density_ae
#print axioms measure_eq_of_equal_density_moduli
#print axioms measure_eq_of_equal_toLp_density_moduli
#print axioms ae_eq_of_nonnegative_density_representations
#print axioms measure_eq_of_equal_toLp_moduli_two_densities

end Cantor.InverseSpectral.InfiniteAbel
