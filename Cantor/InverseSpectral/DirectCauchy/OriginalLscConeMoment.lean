module

public import Cantor.InverseSpectral.DirectCauchy.OriginalContinuousConeMoment
public import Cantor.InverseSpectral.DirectCauchy.LscCarrierApproximation
public import Cantor.InverseSpectral.DirectCauchy.ConeMomentLimit

/-! # Actual finite cone moments for lower semicontinuous original boundary data

Canonical ambient continuous approximation has uniformly controlled
actual Lebesgue Lp seminorms. Its genuine point-measure integrals
converge at every interior point and are monotone. The proved continuous
cone estimate and actual monotone convergence therefore yield a finite
cone moment for the literal measurable harmonic extension. Infinite
boundary values occur only on the stated null sets and are never
silently treated as continuous real values.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti UpperHalfPlane
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal

theorem actual_original_lsc_cone_moment_finite {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (nu : Measure (compactSpectrum E)) (hnu : IsHarmonicMeasureAtInfinity (compactSpectrum E) nu)
    (mu : ℂ→Measure (compactSpectrum E))
    (hmu : ∀p,IsHarmonicMeasureAtPoint (compactSpectrum E) p (mu p)) :
    ∃q : ℝ,1<q ∧ ∀P : ℝ,q<P → ∀Phi : ℝ→ℝ≥0∞,LowerSemicontinuous Phi →
      (∀ᵐt∂volume,Phi t<⊤) → (∀ᵐx∂nu,Phi x.val<⊤) →
      Integrable (fun x : compactSpectrum E => (Phi x.val).toReal) nu →
      MemLp (fun t => (Phi t).toReal) (ENNReal.ofReal P) volume →
      (∫⁻c in compactSpectrum E,
        coneMaximal (boundaryHarmonicIntegral mu (fun x => (Phi x.val).toReal)) c^P)<⊤ := by
  have hK := isCompact_compactSpectrum hE hmin
  letI : CompactSpace (compactSpectrum E) := isCompact_iff_compactSpace.mp hK
  obtain ⟨q,C,hq,hC,hcontinuous⟩ :=
    actual_original_continuous_cone_moment_bound hE hmin hU hk hden nu hnu mu hmu
  refine ⟨q,hq,?_⟩
  intro P hP Phi hPhi hfiniteVol hfiniteNu hPhiI hLp
  have hP0 : 0<P := (zero_lt_one.trans hq).trans hP
  obtain ⟨f,hf0,hfm,hflp,hfi,herror,hconv⟩ :=
    actual_original_lsc_harmonic_approximation hE hmin hU hk hden nu hnu mu hmu
      hPhi hfiniteVol hfiniteNu hPhiI hLp
  have hpointI (n : ℕ) (p : ℂ) : Integrable (f n) (mu p) := by
    letI : IsProbabilityMeasure (mu p) := (hmu p).1
    simpa using! (f n).continuous.continuousOn.integrableOn_compact (μ:=mu p) isCompact_univ
  have hmono : ∀p∈upperHalfPlaneSet,Monotone (fun n => boundaryHarmonicIntegral mu (f n) p) := by
    intro p hp m n hmn
    exact integral_mono (hpointI m p) (hpointI n p) (hfm hmn)
  have hlim : ∀p∈upperHalfPlaneSet,Tendsto (fun n => boundaryHarmonicIntegral mu (f n) p) atTop
      (𝓝 (boundaryHarmonicIntegral mu (fun x => (Phi x.val).toReal) p)) := by
    intro p hp
    exact hconv p (fun hcarrier => (ne_of_gt hp) hcarrier.1)
  let B : ℝ≥0∞ := (ENNReal.ofReal C^P*maximalFunctionConst 1 (P/q))*
    eLpNorm (fun t => (Phi t).toReal) (ENNReal.ofReal P) volume^P
  have hbound (n : ℕ) : (∫⁻c in compactSpectrum E,coneMaximal (boundaryHarmonicIntegral mu (f n)) c^P)≤B := by
    exact (hcontinuous P hP (f n) (hf0 n)).trans
      (mul_le_mul le_rfl (ENNReal.rpow_le_rpow (hflp n).2 hP0.le) zero_le zero_le)
  have ht := cone_moment_le_of_monotone_limit hmono hlim (compactSpectrum E) hP0 hbound
  apply ht.trans_lt
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top
      (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hP0.le ENNReal.ofReal_ne_top))
      (lt_top_iff_ne_top.mpr (maximalFunctionConst_ne_top 1 (P/q))))
    (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hP0.le hLp.eLpNorm_ne_top))

#print axioms actual_original_lsc_cone_moment_finite

end Cantor.InverseSpectral.DirectCauchy
