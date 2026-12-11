module

public import Cantor.InverseSpectral.DirectCauchy.HolomorphicInfinityTails
public import Cantor.InverseSpectral.DirectCauchy.GlobalRadialHardy

/-! # The actual Hardy endpoint from minimal analytic and radial hypotheses

These proofs adapt the checked GlobalRadialHardy proofs by AI agent
/root/cover_asymptotics and reuse its genuine integrable-domination and
L1 Cauchy formula lemmas. Holomorphy off the compact carrier, the actual
infinity normalization and the literal local radial integral suffice.
A full-half-plane boundary-trace class is not an implicit input.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter MeasureTheory Metric Set TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem compact_carrier_radial_lintegral_lt_top {K : Set ℝ} {F : ℂ→ℂ}
    (hK : IsCompact K) (hK01 : K⊆Icc (0:ℝ) 1) (hOmegaHol : DifferentiableOn ℂ F (realCarrier K)ᶜ)
    (hzero : Tendsto (fun z : ℂ => z*F z) (cobounded ℂ) (𝓝 0))
    (hlocal : (∫⁻x in Icc (-1:ℝ) 2,radialMaximal (fun z => ‖F z‖) x)<∞) :
    (∫⁻x : ℝ,radialMaximal (fun z => ‖F z‖) x)<∞ := by
  obtain ⟨g,hg,hg0,hbound⟩ := exists_compact_carrier_radial_tail_majorant hK hK01 hOmegaHol hzero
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


theorem memHardy_one_of_compact_carrier_local_radial {K : Set ℝ} {F : ℂ→ℂ}
    (hK : IsCompact K) (hK01 : K⊆Icc (0:ℝ) 1) (hOmegaHol : DifferentiableOn ℂ F (realCarrier K)ᶜ)
    (hzero : Tendsto (fun z : ℂ => z*F z) (cobounded ℂ) (𝓝 0))
    (hlocal : (∫⁻x in Icc (-1:ℝ) 2,radialMaximal (fun z => ‖F z‖) x)<∞) :
    MemUpperHalfPlaneHardy 1 F := by
  have hhol : DifferentiableOn ℂ F upperHalfPlaneSet := hOmegaHol.mono (by
    intro z hz hcarrier
    exact hz.ne' hcarrier.1)
  obtain ⟨g,hg,hbound⟩ := exists_integrable_domination_of_radial_lintegral hhol
    (compact_carrier_radial_lintegral_lt_top hK hK01 hOmegaHol hzero hlocal)
  exact memHardy_one_of_integrable_domination hhol hg hbound

theorem cauchy_of_compact_carrier_local_radial {K : Set ℝ} {F : ℂ→ℂ}
    (hK : IsCompact K) (hK01 : K⊆Icc (0:ℝ) 1) (hOmegaHol : DifferentiableOn ℂ F (realCarrier K)ᶜ)
    (hzero : Tendsto (fun z : ℂ => z*F z) (cobounded ℂ) (𝓝 0))
    (hlocal : (∫⁻x in Icc (-1:ℝ) 2,radialMaximal (fun z => ‖F z‖) x)<∞)
    {f : ℝ→ℂ}
    (htrace : ∀ᵐx : ℝ,Tendsto (fun y : ℝ => F ((x:ℂ)+(y:ℂ)*I)) (𝓝[>] 0) (𝓝 (f x)))
    {z : ℂ} (hz : 0<z.im) : F z=(2*Real.pi*I)⁻¹*(∫t : ℝ,f t/((t:ℂ)-z)) := by
  have hhol : DifferentiableOn ℂ F upperHalfPlaneSet := hOmegaHol.mono (by
    intro w hw hcarrier
    exact hw.ne' hcarrier.1)
  obtain ⟨g,hg,hbound⟩ := exists_integrable_domination_of_radial_lintegral hhol
    (compact_carrier_radial_lintegral_lt_top hK hK01 hOmegaHol hzero hlocal)
  exact cauchy_formula_of_integrable_domination hhol hg hbound htrace hz


#print axioms compact_carrier_radial_lintegral_lt_top
#print axioms memHardy_one_of_compact_carrier_local_radial
#print axioms cauchy_of_compact_carrier_local_radial

end Cantor.InverseSpectral.DirectCauchy

