module

public import Cantor.MainAssembly.ComplementaryGaps
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # The actual compactified spectral carrier for the direct Cauchy theorem

The map x ↦ 1/(x+1) sends the original nonnegative spectral set to a subset
of (0,1]; its point at infinity is genuinely added as zero. Closedness is
proved using the actual continuous inverse away from zero. The quantitative
Lebesgue transport is Mathlib's kernel-checked one-dimensional Jacobian
theorem, rather than a postulated preservation of homogeneous density.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Set
open scoped Topology ENNReal

def spectralCompactification (x : ℝ) : ℝ := (x+1)⁻¹

def spectralDecompactification (t : ℝ) : ℝ := t⁻¹-1

def compactSpectrum (E : Set ℝ) : Set ℝ := insert 0 (spectralCompactification '' E)

theorem decompactification_compactification {x : ℝ} (hx : x≠-1) :
    spectralDecompactification (spectralCompactification x)=x := by
  simp [spectralDecompactification,spectralCompactification]

theorem compactification_decompactification {t : ℝ} (_ht : t≠0) :
    spectralCompactification (spectralDecompactification t)=t := by
  simp [spectralDecompactification,spectralCompactification]

theorem spectralCompactification_pos {x : ℝ} (hx : 0≤x) :
    0<spectralCompactification x := inv_pos.mpr (by linarith)

theorem spectralCompactification_le_one {x : ℝ} (hx : 0≤x) :
    spectralCompactification x≤1 := by
  rw [spectralCompactification,inv_le_one₀ (by linarith : 0<x+1)]
  linarith

theorem spectralCompactification_injOn : InjOn spectralCompactification (Ici 0) := by
  intro x hx y hy heq
  have hx0 : 0≤x := hx
  have hy0 : 0≤y := hy
  have h := congrArg spectralDecompactification heq
  simpa only [decompactification_compactification (by linarith [hx0] : x≠-1),
    decompactification_compactification (by linarith [hy0] : y≠-1)] using h

theorem compactSpectrum_subset_unit_interval {E : Set ℝ} (hmin : IsLeast E 0) :
    compactSpectrum E⊆Icc (0:ℝ) 1 := by
  rintro t (rfl|⟨x,hx,rfl⟩)
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨(spectralCompactification_pos (hmin.2 hx)).le,
      spectralCompactification_le_one (hmin.2 hx)⟩

theorem isClosed_compactSpectrum {E : Set ℝ} (hE : IsClosed E) (hmin : IsLeast E 0) :
    IsClosed (compactSpectrum E) := by
  have hop : IsOpen (compactSpectrum E)ᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have ht0 : t≠0 := fun heq => ht (heq ▸ mem_insert _ _)
    have hnot : spectralDecompactification t∉E := by
      intro hin
      apply ht
      exact Or.inr ⟨spectralDecompactification t,hin,compactification_decompactification ht0⟩
    have hc : ContinuousAt spectralDecompactification t :=
      (continuousAt_inv₀ ht0).sub_const 1
    have hev : ∀ᶠs : ℝ in 𝓝 t,spectralDecompactification s∉E :=
      hc.preimage_mem_nhds (hE.isOpen_compl.mem_nhds hnot)
    have hne : ∀ᶠs : ℝ in 𝓝 t,s≠0 := isOpen_ne.mem_nhds ht0
    filter_upwards [hev,hne] with s hs hs0
    intro hsK
    rcases hsK with hsK|⟨x,hx,hxs⟩
    · exact hs0 hsK
    · apply hs
      rw [←hxs,decompactification_compactification (by linarith [hmin.2 hx] : x≠-1)]
      exact hx
  exact isOpen_compl_iff.mp hop

theorem isCompact_compactSpectrum {E : Set ℝ} (hE : IsClosed E) (hmin : IsLeast E 0) :
    IsCompact (compactSpectrum E) :=
  isCompact_Icc.of_isClosed_subset (isClosed_compactSpectrum hE hmin)
    (compactSpectrum_subset_unit_interval hmin)

theorem compactSpectrum_endpoints {E : Set ℝ} (hmin : IsLeast E 0) :
    0∈compactSpectrum E ∧ 1∈compactSpectrum E := by
  refine ⟨mem_insert _ _,Or.inr ⟨0,hmin.1,?_⟩⟩
  simp [spectralCompactification]

theorem hasDerivAt_spectralCompactification {x : ℝ} (hx : x≠-1) :
    HasDerivAt spectralCompactification (-((x+1)^2)⁻¹) x := by
  simpa [spectralCompactification,one_div,neg_div] using!
    (((hasDerivAt_id x).add_const 1).inv (by intro heq;apply hx;linarith : x+1≠0))

theorem volume_compactification_image_eq {S : Set ℝ} (hS : MeasurableSet S)
    (hS0 : S⊆Ici 0) :
    volume (spectralCompactification '' S)=
      ∫⁻x in S,ENNReal.ofReal (((x+1)^2)⁻¹) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul hS
    (fun x hx => (hasDerivAt_spectralCompactification (by have hx0 : 0≤x := hS0 hx;linarith : x≠-1)).hasDerivWithinAt)
    (spectralCompactification_injOn.mono hS0) (fun _ => (1:ℝ≥0∞))
  have habs (x : ℝ) : |((x+1)^2)⁻¹|=((x+1)^2)⁻¹ :=
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))
  simpa only [lintegral_one,Measure.restrict_apply_univ,mul_one,abs_neg,habs] using! h

theorem volume_compactification_image_ge {S : Set ℝ} (hS : MeasurableSet S)
    {R : ℝ} (hR : 0≤R) (hSR : S⊆Icc 0 R) :
    ENNReal.ofReal (((R+1)^2)⁻¹)*volume S≤volume (spectralCompactification '' S) := by
  rw [volume_compactification_image_eq hS (fun x hx => (hSR hx).1)]
  calc
    _ = ∫⁻x in S,ENNReal.ofReal (((R+1)^2)⁻¹) := by simp
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with x hx
      apply ENNReal.ofReal_le_ofReal
      apply inv_anti₀ (by nlinarith [(hSR hx).1] : 0<(x+1)^2)
      nlinarith [(hSR hx).1,(hSR hx).2]

#print axioms decompactification_compactification
#print axioms compactification_decompactification
#print axioms spectralCompactification_pos
#print axioms spectralCompactification_le_one
#print axioms spectralCompactification_injOn
#print axioms compactSpectrum_subset_unit_interval
#print axioms isClosed_compactSpectrum
#print axioms isCompact_compactSpectrum
#print axioms compactSpectrum_endpoints
#print axioms hasDerivAt_spectralCompactification
#print axioms volume_compactification_image_eq
#print axioms volume_compactification_image_ge

end Cantor.InverseSpectral.DirectCauchy
