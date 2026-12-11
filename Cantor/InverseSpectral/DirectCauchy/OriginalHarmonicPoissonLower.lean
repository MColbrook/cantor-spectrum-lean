module

public import Cantor.InverseSpectral.DirectCauchy.OriginalPositiveDirichlet
public import Cantor.InverseSpectral.DirectCauchy.HarmonicMeasureAnnulusLower

/-! # Original hypotheses give actual set and annulus harmonic-measure bounds

The original positive Dirichlet construction discharges every solver
premise. Compactification gives the actual lower carrier-density constant
min(kappa,1)^2/100. The true Poisson comparison therefore yields a
strictly positive uniform annulus mass for every actual point harmonic
measure, with no density or measure-comparison assumption.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter InnerProductSpace Metric Set MeasureTheory TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology

variable {E : Set ℝ} [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
  (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0 < kappa)
  (hden : ∀x ∈ E, ∀r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include hE hmin hU hk hden

theorem actual_original_point_harmonic_measure_poisson_lower {p : ℂ} (hp : 0 < p.im)
    (mu : Measure (compactSpectrum E)) (hmu : IsHarmonicMeasureAtPoint (compactSpectrum E) p mu)
    {F : Set ℝ} (hF : MeasurableSet F) :
    (∫t in compactSpectrum E∩F,upperHalfPlanePoissonKernel p t) ≤ (mu.map Subtype.val).real F :=
  actual_point_harmonic_measure_poisson_lower (isClosed_compactSpectrum hE hmin).measurableSet
    (actual_original_positive_dirichlet_solutions hE hmin hU hk hden) hp mu hmu hF

theorem exists_actual_original_point_harmonic_measure_annulus_lower :
    ∃eta : ℝ, 0 < eta ∧ ∀c ∈ compactSpectrum E, ∀R : ℝ, 0 < R → R ≤ 1 →
      ∀M : ℝ, 4/eta ≤ M → ∀mu : Measure (compactSpectrum E),
        IsHarmonicMeasureAtPoint (compactSpectrum E) ((c:ℂ)+(R:ℂ)*I) mu →
          eta/(10*Real.pi) ≤ (mu.map Subtype.val).real
            (compactSpectrum E∩(ball c R \ ball c (R/M))) := by
  let kap : ℝ := min kappa 1
  have hkap : 0 < kap := lt_min hk (by norm_num)
  have hkap1 : kap ≤ 1 := min_le_right _ _
  have hd : ∀x ∈ E, ∀r : ℝ, 0 < r →
      ENNReal.ofReal (kap*r) ≤ volume (E ∩ Ioo (x-r) (x+r)) := by
    intro x hx r hr
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)).trans
      (hden x hx r hr)
  refine ⟨kap^2/100,by positivity,?_⟩
  intro c hc R hR hR1 M hM mu hmu
  have hK := isCompact_compactSpectrum hE hmin
  have ht := compactSpectrum_density hE hmin hkap hkap1 hd hc hR hR1
  have ht' := ENNReal.toReal_mono
    (measure_ne_top_of_subset inter_subset_left hK.measure_lt_top.ne) ht
  rw [ENNReal.toReal_ofReal (by positivity)] at ht'
  have hvol : (kap^2/100)*R ≤ volume.real (compactSpectrum E∩ball c R) := by
    simpa only [Real.ball_eq_Ioo,Measure.real] using! ht'
  exact actual_point_harmonic_measure_annulus_lower hK.measurableSet
    (actual_original_positive_dirichlet_solutions hE hmin hU hk hden)
    (by positivity) hR hM hvol mu hmu

#print axioms actual_original_point_harmonic_measure_poisson_lower
#print axioms exists_actual_original_point_harmonic_measure_annulus_lower

end Cantor.InverseSpectral.DirectCauchy
