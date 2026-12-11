module

public import Cantor.InverseSpectral.DirectCauchy.RadialTails
public import Cantor.InverseSpectral.DirectCauchy.HardyDomination

/-! # Actual global H¹ from local radial integrability and derived tails

The genuine inverse-square tails of a Denjoy Hardy differential extend
local radial integrability to the full real line. Its measurable actual
radial supremum then constructs an integrable almost-everywhere common
majorant. The proved endpoint representation applies without assuming
H¹ membership or global radial domination as extra conclusions.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Metric Set TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem DenjoyHardyDifferential.radial_lintegral_lt_top {K : Set ℝ} {F : ℂ→ℂ}
    (hK : IsCompact K) (hK01 : K⊆Icc (0:ℝ) 1) (hF : DenjoyHardyDifferential K F)
    (hlocal : (∫⁻x in Icc (-1:ℝ) 2,radialMaximal (fun z => ‖F z‖) x)<∞) :
    (∫⁻x : ℝ,radialMaximal (fun z => ‖F z‖) x)<∞ := by
  obtain ⟨g,hg,hg0,hbound⟩ := hF.exists_radial_tail_majorant hK hK01
  have htail : (∫⁻x in (Icc (-1:ℝ) 2)ᶜ,radialMaximal (fun z => ‖F z‖) x)<∞ := by
    calc
      _ ≤ ∫⁻x in (Icc (-1:ℝ) 2)ᶜ,ENNReal.ofReal (g x) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
        exact hbound x (fun hin => hx (Ioo_subset_Icc_self hin))
      _ ≤ (∫⁻x : ℝ,ENNReal.ofReal (g x)) := by
        simpa only [setLIntegral_univ] using! (lintegral_mono_set
          (f:=fun x : ℝ => ENNReal.ofReal (g x)) (μ:=volume) (subset_univ ((Icc (-1:ℝ) 2)ᶜ)))
      _ < ∞ := by
        rw [←ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hg0)]
        exact ENNReal.ofReal_lt_top
  rw [←lintegral_add_compl _ measurableSet_Icc]
  exact ENNReal.add_lt_top.mpr ⟨hlocal,htail⟩

theorem exists_integrable_domination_of_radial_lintegral {F : ℂ→ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hfinite : (∫⁻x : ℝ,radialMaximal (fun z => ‖F z‖) x)<∞) :
    ∃g : ℝ→ℝ,Integrable g ∧
      ∀ᵐx : ℝ,∀y : ℝ,0<y → ‖F ((x:ℂ)+(y:ℂ)*I)‖≤g x := by
  let R : ℝ→ℝ≥0∞ := radialMaximal (fun z => ‖F z‖)
  have hR : Measurable R := measurable_radialMaximal
    (continuous_norm.comp_continuousOn hF.continuousOn)
  have hg : Integrable (fun x => (R x).toReal) :=
    integrable_toReal_of_lintegral_ne_top hR.aemeasurable hfinite.ne
  refine ⟨fun x => (R x).toReal,hg,?_⟩
  have hae : ∀ᵐx : ℝ,R x≠∞ := (ae_lt_top hR hfinite.ne).mono
    (fun _ hx => hx.ne)
  filter_upwards [hae] with x hx y hy
  have hle : ENNReal.ofReal ‖F ((x:ℂ)+(y:ℂ)*I)‖≤R x :=
    le_iSup_of_le y (le_iSup_of_le hy le_rfl)
  have hreal := ENNReal.toReal_mono hx hle
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hreal

theorem DenjoyHardyDifferential.memHardy_one_of_local_radial {K : Set ℝ} {F : ℂ→ℂ}
    (hK : IsCompact K) (hK01 : K⊆Icc (0:ℝ) 1) (hF : DenjoyHardyDifferential K F)
    (hlocal : (∫⁻x in Icc (-1:ℝ) 2,radialMaximal (fun z => ‖F z‖) x)<∞) :
    MemUpperHalfPlaneHardy 1 F := by
  have hhol : DifferentiableOn ℂ F upperHalfPlaneSet := hF.holomorphic.mono (by
    intro z hz hcarrier
    exact hz.ne' hcarrier.1)
  obtain ⟨g,hg,hbound⟩ := exists_integrable_domination_of_radial_lintegral hhol
    (hF.radial_lintegral_lt_top hK hK01 hlocal)
  exact memHardy_one_of_integrable_domination hhol hg hbound

theorem DenjoyHardyDifferential.cauchy_of_local_radial {K : Set ℝ} {F : ℂ→ℂ}
    (hK : IsCompact K) (hK01 : K⊆Icc (0:ℝ) 1) (hF : DenjoyHardyDifferential K F)
    (hlocal : (∫⁻x in Icc (-1:ℝ) 2,radialMaximal (fun z => ‖F z‖) x)<∞)
    {f : ℝ→ℂ}
    (htrace : ∀ᵐx : ℝ,Tendsto (fun y : ℝ => F ((x:ℂ)+(y:ℂ)*I)) (𝓝[>] 0) (𝓝 (f x)))
    {z : ℂ} (hz : 0<z.im) : F z=(2*Real.pi*I)⁻¹*(∫t : ℝ,f t/((t:ℂ)-z)) := by
  have hhol : DifferentiableOn ℂ F upperHalfPlaneSet := hF.holomorphic.mono (by
    intro w hw hcarrier
    exact hw.ne' hcarrier.1)
  obtain ⟨g,hg,hbound⟩ := exists_integrable_domination_of_radial_lintegral hhol
    (hF.radial_lintegral_lt_top hK hK01 hlocal)
  exact cauchy_formula_of_integrable_domination hhol hg hbound htrace hz

#print axioms DenjoyHardyDifferential.radial_lintegral_lt_top
#print axioms exists_integrable_domination_of_radial_lintegral
#print axioms DenjoyHardyDifferential.memHardy_one_of_local_radial
#print axioms DenjoyHardyDifferential.cauchy_of_local_radial

end Cantor.InverseSpectral.DirectCauchy
