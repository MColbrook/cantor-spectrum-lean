module

public import Cantor.InverseSpectral.DirectCauchy.LpIntervalTrace
public import Cantor.InverseSpectral.DirectCauchy.OriginalCauchyRealTrace
public import Cantor.InverseSpectral.DirectCauchy.CauchyTransform.MeasureTrace
public import Cantor.InverseSpectral.DirectCauchy.CauchyBoundary.OriginalImaginary
public import Cantor.InverseSpectral.DirectCauchy.Smirnov.VerticalTrace
public import Cantor.InverseSpectral.DirectCauchy.OriginalHarmonicEquivalence
public import Cantor.InverseSpectral.Realization.GapExhaustion

/-! # Actual reflectionless Cauchy traces of the original harmonic measure

The genuine complex Hardy trace supplies strong Lp slice convergence.
Interval convergence, the actual Green derivative, and the zero carrier
values then force its real part to vanish. The actual Poisson/Fatou
identity fixes the imaginary part and its sign. The result uses every
positive cone aperture and the literal pushed harmonic measure.

The final theorem constructs the density and the finite exhaustion from
the original closed, unbounded, homogeneous set; no boundary trace,
reflectionless identity, or extra Lp assumption is retained.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter MeasureTheory Set TauCeti
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal ComplexConjugate

theorem actual_original_compact_cauchy_reflectionless_of_density {E : Set ℝ}
    (enum : ℕ≃ComplementaryGap E) (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
    (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
    (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (mu : Measure (compactSpectrum E)) (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu)
    {w : ℝ→ℝ} (hw : Integrable w volume) (hw0 : ∀ᵐt∂volume,0≤w t)
    (hrepr : volume.withDensity (fun t => ENNReal.ofReal (w t))=compactCauchyMeasure mu)
    {p : ℝ≥0∞} (hp : 1<p) (hpt : p≠∞) (hwp : MemLp w p volume) :
    ∀ᵐ(x : ℝ) ∂volume.restrict (compactSpectrum E),
      HasUpperNontangentialTrace (resolventTransform (compactCauchyMeasure mu)) x
        (I*(Real.pi*w x:ℂ)) ∧
      HasLowerNontangentialTrace (resolventTransform (compactCauchyMeasure mu)) x
        (-(I*(Real.pi*w x:ℂ))) := by
  letI : IsProbabilityMeasure mu := hmu.1
  letI : IsFiniteMeasure (compactCauchyMeasure mu) := by
    change IsFiniteMeasure (mu.map Subtype.val)
    infer_instance
  obtain ⟨f,hnt,hvertical,hLp⟩ :=
    CauchyTransform.exists_resolventTransform_boundary_trace_of_density hw hw0 hrepr hp hpt hwp
  obtain ⟨hfR,hinterval⟩ :=
    negative_real_trace_data_of_global_eLpNorm_sub (Lp.memLp f) hp.le hLp
  have hreal := original_cauchy_real_trace_zero_of_slice_convergence enum D labels ha hb
    hE hmin hU hk hk1 hden hmu hfR hinterval
  have himag := ae_im_resolventTransform_upper_nontangential_of_density hw hw0 hrepr
  filter_upwards [hreal,ae_restrict_of_ae hnt,ae_restrict_of_ae hvertical,
    ae_restrict_of_ae himag] with x hxR hxNT hxV hxI
  have hxIm : (f x).im=Real.pi*w x := by
    have h1 := Complex.continuous_im.continuousAt.tendsto.comp hxV
    have h2 := (hxI 1 zero_lt_one).comp (upper_vertical_tendsto_cone x zero_lt_one)
    exact tendsto_nhds_unique h1 h2
  have hfx : f x=I*(Real.pi*w x:ℂ) := by
    apply Complex.ext
    · simpa [mul_re] using hxR
    · simpa [mul_im] using hxIm
  have hupper : HasUpperNontangentialTrace (resolventTransform (compactCauchyMeasure mu)) x
      (I*(Real.pi*w x:ℂ)) := by
    intro aperture haperture
    rw [←hfx]
    exact (hxNT (aperture+1)).mono_left (upperCone_filter_le_canonical x aperture)
  refine ⟨hupper,?_⟩
  intro aperture haperture
  have ht := Complex.continuous_conj.continuousAt.tendsto.comp
    ((hupper aperture haperture).comp (conj_lowerCone_tendsto_upperCone x aperture))
  simpa only [Function.comp_def,(compactCauchyMeasure mu).resolventTransform_conj,
    Complex.conj_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul] using ht

theorem exists_actual_original_compact_cauchy_reflectionless {E : Set ℝ}
    [Infinite (ComplementaryGap E)] (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    (mu : Measure (compactSpectrum E)) (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) :
    ∃w : ℝ→ℝ,Measurable w ∧ Integrable w volume ∧ (∀t,0≤w t) ∧
      (∀t∉compactSpectrum E,w t=0) ∧
      volume.withDensity (fun t => ENNReal.ofReal (w t))=compactCauchyMeasure mu ∧
      (∃p : ℝ,1<p ∧ MemLp w (ENNReal.ofReal p) volume) ∧
      (∀ᵐ(x : ℝ) ∂volume.restrict (compactSpectrum E),0<w x) ∧
      ∀ᵐ(x : ℝ) ∂volume.restrict (compactSpectrum E),
        HasUpperNontangentialTrace (resolventTransform (compactCauchyMeasure mu)) x
          (I*(Real.pi*w x:ℂ)) ∧
        HasLowerNontangentialTrace (resolventTransform (compactCauchyMeasure mu)) x
          (-(I*(Real.pi*w x:ℂ))) := by
  letI : IsProbabilityMeasure mu := hmu.1
  obtain ⟨hac,w,p,A,hA,hwm,hwi,hw0,hwK,hrepr,hA1,hp,hwp⟩ :=
    actual_original_harmonic_measure_density hE hmin hU hk hden mu hmu
  have hrepr' : volume.withDensity (fun t => ENNReal.ofReal (w t))=compactCauchyMeasure mu :=
    hrepr
  refine ⟨w,hwm,hwi,hw0,hwK,hrepr',⟨p,hp,hwp⟩,
    actual_original_harmonic_density_pos hE hmin hU hk hden mu hmu hwm hw0 hrepr,?_⟩
  let kap : ℝ := min kappa 1
  have hkap : 0<kap := lt_min hk zero_lt_one
  have hd : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kap*r)≤volume (E∩Ioo (x-r) (x+r)) := by
    intro x hx r hr
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)).trans
      (hden x hx r hr)
  obtain ⟨enum,D,labels,ha,hb,c,hc,s,hs,hlim⟩ :=
    exists_actual_gap_critical_subsequence hmin hkap hd
  exact actual_original_compact_cauchy_reflectionless_of_density enum D labels ha hb hE hmin hU
    hkap (min_le_right _ _) hd mu hmu hwi (Eventually.of_forall hw0) hrepr'
    (ENNReal.one_lt_ofReal.mpr hp)
    ENNReal.ofReal_ne_top hwp

#print axioms actual_original_compact_cauchy_reflectionless_of_density
#print axioms exists_actual_original_compact_cauchy_reflectionless

end Cantor.InverseSpectral.DirectCauchy
