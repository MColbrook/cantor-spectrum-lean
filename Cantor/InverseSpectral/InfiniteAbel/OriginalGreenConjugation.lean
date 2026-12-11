module

public import Cantor.InverseSpectral.InfiniteAbel.GreenBoundarySeries.OriginalPoisson
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-! # Conjugation of the actual original Green function at every real pole

The reflected function has the same real boundary datum. The proved
logarithmic Poisson formula identifies it with the original function in
the upper half-plane. Reflection then handles the lower half-plane;
real points and poles on the carrier are included explicitly.

This reuses the actual original Green regularity and Cover's proved
Poisson formula, rather than assuming a symmetry or a representing measure.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open UpperHalfPlane (upperHalfPlaneSet)
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open scoped Topology ENNReal ComplexConjugate

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

include hE hmin hU

theorem originalGreen_conj (p : ℝ) (z : ℂ) :
    originalDenjoyGreen d.original p (conj z)=originalDenjoyGreen d.original p z := by
  by_cases hp : p∈E
  · simp only [originalDenjoyGreen_zero_of_pole_mem d.enumeration d.original d.labels
      d.original_left d.original_right hmin hp]
  · have hpΩ : (p : ℂ)∈(realCarrier E)ᶜ := fun h=>hp h.2
    have hden0 : ENNReal.ofReal d.densityConstant≤volume (E∩Ioo (-1) 1) := by
      simpa only [mul_one,zero_sub,zero_add] using d.density 0 hmin.1 1 (by norm_num)
    have hc := continuousOn_originalDenjoyGreen d.enumeration d.original d.labels
      d.original_left d.original_right hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density hpΩ
    have hh := harmonicOnNhd_originalDenjoyGreen d.enumeration d.original d.labels
      d.original_left d.original_right hE hmin hU d.densityConstant_pos hden0 hpΩ
    have hnonneg := originalDenjoyGreen_nonneg d.enumeration d.original d.labels
      d.original_left d.original_right hE hmin d.densityConstant_pos hden0 p
    have hreg := continuous_originalGreenRegularPart d.enumeration d.original d.labels
      d.original_left d.original_right hE hmin hU d.densityConstant_pos d.densityConstant_le_one d.density hpΩ
    obtain ⟨R,M,hR,hM,hext⟩ := exists_exterior_originalGreen_bound d.enumeration d.original d.labels
      d.original_left d.original_right hE hmin d.densityConstant_pos hden0 p
    have hcp {w : ℂ} (hw : w≠(p : ℂ)) : conj w≠(p : ℂ) := by
      intro heq
      have heq' := congrArg (conj : ℂ→ℂ) heq
      simp only [conj_conj,conj_ofReal] at heq'
      exact hw heq'
    have hupper (w : ℂ) (hw : w∈upperHalfPlaneSet) :
        originalDenjoyGreen d.original p (conj w)=originalDenjoyGreen d.original p w := by
      have hrc : ContinuousOn (fun q=>originalDenjoyGreen d.original p (conj q))
          ({(p : ℂ)} : Set ℂ)ᶜ := by
        apply hc.comp Complex.continuous_conj.continuousOn
        intro q hq
        exact hcp hq
      have hrh : HarmonicOnNhd (fun q=>originalDenjoyGreen d.original p (conj q))
          upperHalfPlaneSet := by
        intro q hq
        have hqi : 0<q.im := hq
        have hqΩ : conj q∈(realCarrier E)ᶜ \ {(p : ℂ)} := by
          refine ⟨?_,?_⟩
          · intro h
            have hi := h.1
            simp only [conj_im] at hi
            linarith
          · intro heq
            have hi := congrArg Complex.im (mem_singleton_iff.mp heq)
            simp only [conj_im,ofReal_im] at hi
            linarith
        simpa only [Function.comp_def,Complex.conjLIE_apply] using!
          (harmonicAt_comp_linearIsometryEquiv_right_iff Complex.conjLIE).mpr (hh _ hqΩ)
      have hrreg (q : ℂ) (hqp : q≠(p : ℂ)) :
          originalDenjoyGreen d.original p (conj q)=
            originalGreenRegularPart d.original p (conj q)-Real.log ‖q-(p : ℂ)‖ := by
        have hn : ‖conj q-(p : ℂ)‖=‖q-(p : ℂ)‖ := by
          simpa only [map_sub,conj_ofReal] using norm_conj (q-(p : ℂ))
        rw [originalGreenRegularPart_of_ne d.original p (hcp hqp),hn]
        ring
      have hr := poisson_eq_of_logarithmic_regular_part hrc hrh
        (fun q=>hnonneg (conj q)) (hreg.comp Complex.continuous_conj) hrreg
        (fun q hq=>hext (conj q) (by simpa only [norm_conj] using hq)) hw
      simp only [conj_ofReal] at hr
      exact hr.trans (d.originalGreen_eq_boundary_poisson hE hmin hU p hw).symm
    rcases lt_trichotomy 0 z.im with hz|hz|hz
    · exact hupper z hz
    · have heq : conj z=z := by
        apply Complex.ext <;> simp [← hz]
      rw [heq]
    · have hcz : conj z∈upperHalfPlaneSet := by
        change 0<(conj z).im
        simp only [conj_im]
        linarith
      have heq := hupper (conj z) hcz
      simpa only [conj_conj] using heq.symm

#print axioms originalGreen_conj

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
