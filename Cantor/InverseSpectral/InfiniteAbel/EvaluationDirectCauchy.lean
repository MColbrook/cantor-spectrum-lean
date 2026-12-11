module

public import Cantor.InverseSpectral.InfiniteAbel.ActualEvaluationDifferential
public import Cantor.InverseSpectral.DirectCauchy.OriginalDirectCauchy
public import Cantor.InverseSpectral.DirectCauchy.BoundaryCauchyMass

/-! # Genuine direct Cauchy gives zero total evaluation jump

The actual constructed global evaluation differential has every
holomorphy, power-majorant and infinity condition proved. Actual source
traces transfer through its equality at every nonreal point. Given
those literal integrable source traces, the original-only NT DCT
and the proved complex boundary-mass asymptotic yield zero total jump.
No Cauchy formula, Hardy membership or moment identity is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Bornology Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy
open scoped Topology ENNReal BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem actual_evaluation_source_zero_jump
    {mu : Measure (compactSpectrum E)} (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    (theta psi : Divisors ℕ) (nu : Measure ℝ) [IsFiniteMeasure nu]
    (hs : nu (compactSpectrum E)ᶜ=0)
    (hprod : ∀z : ℂ,z.im≠0 → resolventTransform nu z=
      (∏'j,(z-(d.compactDivisorNode theta j : ℂ))/(z-(d.compactGreenReference hE hmin hU j : ℂ)))*
        resolventTransform (compactCauchyMeasure mu) z)
    (heq : d.originalAbelMap hE hmin hU theta=d.originalAbelMap hE hmin hU psi)
    {plus minus : ℝ→ℂ} (hp : IntegrableOn plus (compactSpectrum E))
    (hm : IntegrableOn minus (compactSpectrum E))
    (htp : ∀ᵐt∂volume.restrict (compactSpectrum E),
      HasUpperNontangentialTrace (d.evaluationSource hE hmin hU theta psi nu) t (plus t))
    (htm : ∀ᵐt∂volume.restrict (compactSpectrum E),
      HasLowerNontangentialTrace (d.evaluationSource hE hmin hU theta psi nu) t (minus t)) :
    (∫t in compactSpectrum E,plus t-minus t)=0 := by
  letI : Infinite (ComplementaryGap E) := Infinite.of_injective d.enumeration d.enumeration.injective
  obtain ⟨F,hF,hSource,hPower,hZero⟩ :=
    d.exists_actual_equal_character_evaluation_differential hE hmin hU hmu hgap theta psi nu hs hprod heq
  have hplus : ∀ᵐt∂volume.restrict (compactSpectrum E),HasUpperNontangentialTrace F t (plus t) := by
    filter_upwards [htp] with t ht
    intro aperture ha
    apply (ht aperture ha).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzi : z.im≠0 := ne_of_gt hz.1
    exact (hSource ⟨fun h=>hzi (by rw [h,zero_im]),kelvinCoordinate_not_mem_ray_of_im_ne_zero hzi⟩).symm
  have hminus : ∀ᵐt∂volume.restrict (compactSpectrum E),HasLowerNontangentialTrace F t (minus t) := by
    filter_upwards [htm] with t ht
    intro aperture ha
    apply (ht aperture ha).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzi : z.im≠0 := ne_of_lt hz.1
    exact (hSource ⟨fun h=>hzi (by rw [h,zero_im]),kelvinCoordinate_not_mem_ray_of_im_ne_zero hzi⟩).symm
  have hClass : NontangentialDenjoyHardyDifferential (compactSpectrum E) F :=
    ⟨hF.differentiableOn,hZero,hPower,plus,minus,hp,hm,hplus,hminus⟩
  have hFormula := actual_original_nontangential_cauchy_formula hE hmin hU
    d.densityConstant_pos d.density hClass hp hm hplus hminus
  exact integral_boundary_jump_eq_zero_of_cauchy_formula (isClosed_compactSpectrum hE hmin).measurableSet
    (compactSpectrum_subset_unit_interval hmin) hp hm hZero hFormula

#print axioms actual_evaluation_source_zero_jump

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
