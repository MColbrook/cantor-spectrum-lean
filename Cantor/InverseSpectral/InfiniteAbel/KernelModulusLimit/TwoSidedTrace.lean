module

public import Cantor.InverseSpectral.InfiniteAbel.KernelModulusLimit.BoundaryTrace
public import Cantor.InverseSpectral.DirectCauchy.CauchyBoundary.NontangentialImaginary
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Actual source traces from both sides of the compact carrier

Reflection is applied to the actual holomorphic branch and harmonic
majorant. It does not assert that the two boundary values coincide or
that the branch is single-valued through the real gaps.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti
open UpperHalfPlane (upperHalfPlaneSet)
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary Cantor.InverseSpectral.InfiniteAbel
open Cantor.InverseSpectral.DirectCauchy Cantor.InverseSpectral.DirectCauchy.CauchyTransform
open scoped Topology ENNReal BigOperators ComplexConjugate

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem kelvinCoordinate_not_mem_ray_of_im_ne_zero {w : ℂ} (hw : w.im≠0) :
    kelvinCoordinate w∉realRay 0 := by
  have hw0 : w≠0 := fun heq=>hw (by rw [heq,zero_im])
  have hn := ne_of_gt (Complex.normSq_pos.mpr hw0)
  have him : (kelvinCoordinate w).im≠0 := by
    simp only [kelvinCoordinate,sub_im,one_im,sub_zero,inv_im]
    exact div_ne_zero (neg_ne_zero.mpr hw) hn
  exact fun h=>him h.1

theorem exists_actual_sourceCompactBranch_two_sided_trace
    (hgap : Summable (fun g : ComplementaryGap E=>g.width))
    {mu : Measure (compactSpectrum E)}
    (hmu : IsHarmonicMeasureAtInfinity (compactSpectrum E) mu) (theta : Divisors ℕ) :
    ∃fplus fminus : ℝ→ℂ,AEStronglyMeasurable fplus volume ∧ AEStronglyMeasurable fminus volume ∧
      ∀ᵐx : ℝ,∀aperture : ℝ,0<aperture →
        Tendsto (d.sourceCompactBranch hE hmin hU theta)
          (𝓝[upperNontangentialCone x aperture] (x : ℂ)) (𝓝 (fplus x)) ∧
        Tendsto (d.sourceCompactBranch hE hmin hU theta)
          (𝓝[lowerNontangentialCone x aperture] (x : ℂ)) (𝓝 (fminus x)) := by
  obtain ⟨V,hVH,hV0,hVmaj⟩ := d.exists_actual_global_source_modulus_majorant hE hmin hU hgap hmu theta
  let F : ℂ→ℂ := d.sourceCompactBranch hE hmin hU theta
  have hsub {w : ℂ} (hw : w.im≠0) : w∈(realCarrier (compactSpectrum E))ᶜ := fun h=>hw h.1
  have hFd {w : ℂ} (hw : w.im≠0) : DifferentiableAt ℂ F w := by
    have hw0 : w≠0 := fun heq=>hw (by rw [heq,zero_im])
    have hT : AnalyticAt ℂ kelvinCoordinate w := (analyticAt_id.inv hw0).sub analyticAt_const
    exact ((d.analyticOnNhd_sourceKernelBranch hE hmin hU hgap theta
      (kelvinCoordinate w) (kelvinCoordinate_not_mem_ray_of_im_ne_zero hw)).comp hT).differentiableAt
  have hconjne {w : ℂ} (hw : w∈upperHalfPlaneSet) : (conj w).im≠0 := by
    rw [conj_im]
    exact neg_ne_zero.mpr (ne_of_gt hw)
  have hFconj : DifferentiableOn ℂ (fun w=>conj (F (conj w))) upperHalfPlaneSet := by
    intro w hw
    have hh := (hFd (hconjne hw)).conj_conj
    simpa only [Function.comp_def,conj_conj] using hh.differentiableWithinAt
  have hVconj : HarmonicOnNhd (fun w=>V (conj w)) upperHalfPlaneSet := by
    intro w hw
    simpa only [Function.comp_def,Complex.conjLIE_apply] using!
      (harmonicAt_comp_linearIsometryEquiv_right_iff Complex.conjLIE).mpr (hVH _ (hsub (hconjne hw)))
  have hmaj : ∀w∈upperHalfPlaneSet,‖conj (F (conj w))‖^2≤V (conj w) := by
    intro w hw
    rw [norm_conj]
    change ‖d.sourceKernelBranch hE hmin hU theta (kelvinCoordinate (conj w))‖^2≤_
    rw [←d.sourceSquareLimit_eq_slit hE hmin hU theta (kelvinCoordinate_not_mem_ray_of_im_ne_zero (hconjne hw))]
    exact hVmaj _ (hsub (hconjne hw))
  obtain ⟨fminus,hm,htm⟩ := exists_finite_nontangential_trace_of_harmonic_square_majorant
    hFconj hVconj (fun w hw=>hV0 _ (hsub (hconjne hw))) hmaj
  obtain ⟨fplus,hp,htp⟩ := d.exists_actual_sourceCompactBranch_nontangential_trace hE hmin hU hgap hmu theta
  refine ⟨fplus,fun x=>conj (fminus x),hp,Complex.continuous_conj.comp_aestronglyMeasurable hm,?_⟩
  filter_upwards [htp,htm] with x hxplus hxmin
  intro aperture ha
  refine ⟨(hxplus (aperture+1)).mono_left (upperCone_filter_le_canonical x aperture),?_⟩
  have ht := ((hxmin (aperture+1)).mono_left (upperCone_filter_le_canonical x aperture)).comp
    (conj_lowerCone_tendsto_upperCone x aperture)
  simpa only [Function.comp_def,conj_conj] using Complex.continuous_conj.continuousAt.tendsto.comp ht

#print axioms kelvinCoordinate_not_mem_ray_of_im_ne_zero
#print axioms exists_actual_sourceCompactBranch_two_sided_trace

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
