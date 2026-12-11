module

public import Cantor.InverseSpectral.DirectCauchy.OriginalOrdinaryMaximal
public import Cantor.InverseSpectral.DirectCauchy.ConeVerticalHarnack
public import Cantor.InverseSpectral.DirectCauchy.ConeMaximal

/-! # Original hypotheses give the genuine nontangential maximal estimate

The actual continuous carrier Dirichlet solution identifies the literal
point-measure integral everywhere. The proved uniform cone Harnack and
the original-only vertical ordinary-maximal estimate then bound its
actual cone supremum. Every analytic constant is constructed internally.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti UpperHalfPlane
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal

theorem actual_original_cone_integral_le_ordinary_maximal {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (nu : Measure (compactSpectrum E)) (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    (mu : ℂ→Measure (compactSpectrum E))
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p)) :
    ∃q C : ℝ,1<q ∧ 0≤C ∧ ∀f : C(compactSpectrum E,ℝ),(∀x,0≤f x) →
      ∀c∈compactSpectrum E,
        coneMaximal (boundaryHarmonicIntegral mu f) c≤
          ENNReal.ofReal C*ENNReal.ofReal (carrierPowerMaximal f q c) := by
  obtain ⟨q,C,hq,hC,hvertical⟩ :=
    actual_original_vertical_integral_le_ordinary_maximal hE hmin hU hk hden nu hnu mu hmu
  obtain ⟨CH,hCH,hcone⟩ := exists_uniform_cone_vertical_harnack
  have hCH0 : 0≤CH := zero_le_one.trans hCH
  refine ⟨q,CH*C,hq,mul_nonneg hCH0 hC,?_⟩
  intro f hf c hc
  obtain ⟨W,hW0⟩ := actual_original_positive_dirichlet_solutions hE hmin hU hk hden f hf
  have hH (p : ℂ) : boundaryHarmonicIntegral mu f p=W.extension p := (hmu p).2.2 f W
  have hu : HarmonicOnNhd W.extension upperHalfPlaneSet := W.harmonic.mono (by
    intro z hz hcarrier
    exact (ne_of_gt hz) hcarrier.1)
  unfold coneMaximal
  apply iSup_le
  intro z
  apply iSup_le
  intro hz
  rw [hH z]
  have hv := hvertical f hf c hc z.im hz.1
  rw [(hmu _).2.2 f W] at hv
  have hh := hcone W.extension hu (fun z _ => hW0 z) c z hz.1 hz.2
  have hbound : W.extension z≤(CH*C)*carrierPowerMaximal f q c := by
    calc
      W.extension z≤CH*W.extension ((c:ℂ)+(z.im:ℂ)*I) := hh
      _≤CH*(C*carrierPowerMaximal f q c) := mul_le_mul_of_nonneg_left hv hCH0
      _=(CH*C)*carrierPowerMaximal f q c := by ring
  simpa only [ENNReal.ofReal_mul (mul_nonneg hCH0 hC)] using! ENNReal.ofReal_le_ofReal hbound

#print axioms actual_original_cone_integral_le_ordinary_maximal

end Cantor.InverseSpectral.DirectCauchy
