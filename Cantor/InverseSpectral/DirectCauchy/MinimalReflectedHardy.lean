module

public import Cantor.InverseSpectral.DirectCauchy.MinimalHardyEndpoint
public import Cantor.InverseSpectral.DirectCauchy.VerticalTraceExtension
public import Cantor.InverseSpectral.DirectCauchy.ReflectedHardy

/-! # Lower Cauchy cancellation from minimal hypotheses and vertical traces

These proofs adapt ReflectedHardy by AI agent /root/cover_asymptotics.
Only holomorphy off the carrier, the literal infinity normalization,
local radial integrability and actual vertical trace limits are used.
No stronger full-half-plane trace class is an implicit input.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter MeasureTheory Metric Set TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal ComplexConjugate

theorem reflection_holomorphic_off_real_carrier {K : Set ℝ} {F : ℂ→ℂ}
    (hOmegaHol : DifferentiableOn ℂ F (realCarrier K)ᶜ) :
    DifferentiableOn ℂ (conjugateReflection F) (realCarrier K)ᶜ := by
  apply differentiableOn_conj_conj_of_symmetric _ hOmegaHol
  intro z hz
  simpa only [mem_compl_iff,realCarrier,mem_setOf_eq,Complex.conj_im,Complex.conj_re,
    neg_eq_zero] using hz

theorem reflected_radial_lintegral_of_compact_carrier
    {K : Set ℝ} {F : ℂ→ℂ} (hK : IsCompact K) (hK01 : K⊆Icc (0:ℝ) 1)
    (hOmegaHol : DifferentiableOn ℂ F (realCarrier K)ᶜ)
    (hzero : Tendsto (fun z : ℂ => z*F z) (cobounded ℂ) (𝓝 0))
    (hlocal : (∫⁻x in Icc (-1:ℝ) 2,
      radialMaximal (fun z => ‖conjugateReflection F z‖) x)<∞) :
    (∫⁻x : ℝ,radialMaximal (fun z => ‖conjugateReflection F z‖) x)<∞ := by
  obtain ⟨C,hC,hbound⟩ := exists_compact_carrier_outer_strip_bound hK hK01 hOmegaHol hzero
  let g : ℝ→ℝ := fun x => C/(1+x^2)
  have hg : Integrable g := by
    simpa only [g,div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul C
  have hg0 : ∀x,0≤g x := fun _ => by dsimp only [g];positivity
  have htailbound (x : ℝ) (hx : x∉Icc (-1:ℝ) 2) :
      radialMaximal (fun z => ‖conjugateReflection F z‖) x≤ENNReal.ofReal (g x) := by
    have hxsplit : x≤-1 ∨ 2≤x := by
      have hx' : x∉Ioo (-1:ℝ) 2 := fun hin => hx (Ioo_subset_Icc_self hin)
      simpa only [mem_Ioo,not_and_or,not_lt] using hx'
    apply iSup_le
    intro y
    apply iSup_le
    intro hy
    have hb := hbound (conj ((x:ℂ)+(y:ℂ)*I)) (by simpa using hxsplit)
    have hnorm : x^2≤‖(x:ℂ)+(y:ℂ)*I‖^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp
      nlinarith [sq_nonneg y]
    apply ENNReal.ofReal_le_ofReal
    simp only [conjugateReflection,norm_conj] at hb ⊢
    exact hb.trans (div_le_div_of_nonneg_left hC.le (by positivity) (by linarith))
  have htail : (∫⁻x in (Icc (-1:ℝ) 2)ᶜ,
      radialMaximal (fun z => ‖conjugateReflection F z‖) x)<∞ := by
    calc
      _ ≤ ∫⁻x in (Icc (-1:ℝ) 2)ᶜ,ENNReal.ofReal (g x) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
        exact htailbound x hx
      _ ≤ ∫⁻x : ℝ,ENNReal.ofReal (g x) := by
        simpa only [setLIntegral_univ] using! lintegral_mono_set
          (f:=fun x : ℝ => ENNReal.ofReal (g x)) (μ:=volume) (subset_univ ((Icc (-1:ℝ) 2)ᶜ))
      _ < ∞ := by
        rw [←ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hg0)]
        exact ENNReal.ofReal_lt_top
  rw [←lintegral_add_compl _ measurableSet_Icc]
  exact ENNReal.add_lt_top.mpr ⟨hlocal,htail⟩

theorem lower_trace_cauchy_eq_zero_of_vertical_carrier
    {K : Set ℝ} {F : ℂ→ℂ} (hK : IsCompact K) (hK01 : K⊆Icc (0:ℝ) 1)
    (hOmegaHol : DifferentiableOn ℂ F (realCarrier K)ᶜ)
    (hzero : Tendsto (fun z : ℂ => z*F z) (cobounded ℂ) (𝓝 0))
    (hlocal : (∫⁻x in Icc (-1:ℝ) 2,
      radialMaximal (fun z => ‖conjugateReflection F z‖) x)<∞)
    {minus : ℝ→ℂ}
    (hminus : ∀ᵐ(x : ℝ) ∂volume.restrict K,
      Tendsto (fun y : ℝ => F ((x:ℂ)-(y:ℂ)*I)) (𝓝[>] 0) (𝓝 (minus x))) :
    Integrable (fullBoundaryTrace K F minus) ∧
      ∀z : ℂ,0<z.im → (∫t : ℝ,fullBoundaryTrace K F minus t/((t:ℂ)-z))=0 := by
  have hhol : DifferentiableOn ℂ (conjugateReflection F) upperHalfPlaneSet :=
    (reflection_holomorphic_off_real_carrier hOmegaHol).mono (by intro z hz hcarrier;exact hz.ne' hcarrier.1)
  obtain ⟨g,hg,hbound⟩ := exists_integrable_domination_of_radial_lintegral hhol
    (reflected_radial_lintegral_of_compact_carrier hK hK01 hOmegaHol hzero hlocal)
  have htrace : ∀ᵐx : ℝ,Tendsto
      (fun y : ℝ => conjugateReflection F ((x:ℂ)+(y:ℂ)*I)) (𝓝[>] 0)
      (𝓝 (conj (fullBoundaryTrace K F minus x))) := by
    filter_upwards [full_line_lower_trace_of_vertical_carrier hK.isClosed hOmegaHol hminus] with x hx
    simpa only [conjugateReflection,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,
      mul_neg,←sub_eq_add_neg,Function.comp_def] using! Complex.continuous_conj.continuousAt.tendsto.comp hx
  have hHardy := memHardy_one_of_integrable_domination hhol hg hbound
  have hf : Integrable (fun x => conj (fullBoundaryTrace K F minus x)) :=
    memLp_one_iff_integrable.mp (hHardy.memLp_of_ae_tendsto_slice htrace)
  have hP : DifferentiableOn ℂ
      (upperHalfPlanePoissonIntegralFun (fun x => conj (fullBoundaryTrace K F minus x)))
      upperHalfPlaneSet := hhol.congr (fun w hw =>
        (eq_poisson_of_integrable_domination hhol hg hbound htrace hw).symm)
  refine ⟨?_,?_⟩
  · have hmMeas : AEStronglyMeasurable (fullBoundaryTrace K F minus) := by
      simpa only [Function.comp_def,conj_conj] using!
        Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable
    exact (integrable_norm_iff hmMeas).mp (by simpa only [norm_conj] using! hf.norm)
  · intro z hz
    have hzero := L1_cauchy_integral_lower_eq_zero hf hP (w:=conj z) (by simpa using hz)
    have hc := congrArg conj hzero
    simpa only [←integral_conj,map_div₀,map_sub,Complex.conj_ofReal,conj_conj,map_zero] using! hc

#print axioms reflection_holomorphic_off_real_carrier
#print axioms reflected_radial_lintegral_of_compact_carrier
#print axioms lower_trace_cauchy_eq_zero_of_vertical_carrier

end Cantor.InverseSpectral.DirectCauchy
