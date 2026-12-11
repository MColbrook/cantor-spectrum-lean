module

public import Cantor.InverseSpectral.HomogeneousPW.PoissonExtension
public import Cantor.InverseSpectral.HomogeneousPW.HalfPlaneTruncation
public import Cantor.InverseSpectral.HomogeneousPW.DenjoyPerron
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-! # The actual Poisson-to-Perron subsolution on a finite Denjoy domain

Continuous nonnegative boundary data supported in the allocated real set
is extended by its actual Poisson integral and reflected evenly. A positive
threshold makes the reflected extension identically zero near every real
gap point. The proved subharmonic function then belongs to the literal
Perron family whenever its outer-circle bound is below that threshold.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology Filter
open scoped Topology ENNReal NNReal ComplexConjugate

theorem foldUpper_eq_conj {z : ℂ} (hz : z.im<0) : foldUpper z=conj z := by
  apply Complex.ext <;> simp [foldUpper,abs_of_neg hz]

theorem evenDensityPoisson_lower {f : ℝ→ℝ≥0} {z : ℂ} (hz : z.im<0) :
    evenDensityPoisson f z=densityPoisson f (conj z) := by
  rw [evenDensityPoisson,Function.comp_apply,foldUpper_eq_conj hz,closedDensityPoisson]
  exact if_pos (by simpa only [conj_im] using neg_pos.mpr hz)

theorem evenDensityPoisson_harmonic_upper (f : ℝ→ℝ≥0) :
    HarmonicOnNhd (evenDensityPoisson f) {z : ℂ | 0<z.im} := by
  intro z hz
  apply (harmonicAt_congr_nhds ?_).mpr
    (harmonicOnNhd_upperHalfPlanePoissonIntegral (volume.withDensity fun x=>(f x:ℝ≥0∞)) z hz)
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  exact evenDensityPoisson_upper hw

theorem evenDensityPoisson_harmonic_lower (f : ℝ→ℝ≥0) :
    HarmonicOnNhd (evenDensityPoisson f) {z : ℂ | z.im<0} := by
  intro z hz
  have hconj : 0<(conj z).im := by simpa only [conj_im] using neg_pos.mpr hz
  have hh := (harmonicAt_comp_linearIsometryEquiv_right_iff conjLIE
    (f:=densityPoisson f) (x:=z)).mpr
      (harmonicOnNhd_upperHalfPlanePoissonIntegral (volume.withDensity fun x=>(f x:ℝ≥0∞)) (conj z) hconj)
  apply (harmonicAt_congr_nhds ?_).mpr hh
  filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hz] with w hw
  simpa only [Function.comp_apply,conjLIE_apply] using evenDensityPoisson_lower hw

end Cantor.InverseSpectral.HomogeneousPW

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology Filter
open Cantor.InverseSpectral.HomogeneousPW
open scoped Topology ENNReal NNReal

variable {N : ℕ} (D : FiniteGapData N)

theorem densityPoisson_sub_le_boundedDenjoyPerron {f : ℝ→ℝ≥0} (hf : Continuous f)
    (hf1 : ∀x,(f x:ℝ)≤1) {A : Set ℝ} (hA : A⊆D.finiteBands)
    (hsupport : Function.support (fun x=>(f x:ℝ))⊆A)
    {R ε : ℝ} (hε : 0<ε)
    (houter : ∀z∈sphere (0:ℂ) R,evenDensityPoisson f z≤ε)
    {z : ℂ} (hz : z∈closure (D.boundedDenjoyDomain R)) (hzim : 0<z.im) :
    densityPoisson f z-ε≤D.boundedDenjoyPerron R A z := by
  have hreal : ∀w∈D.boundedDenjoyDomain R,w.im=0 → evenDensityPoisson f w=0 := by
    intro w hw him
    have hwr : (w.re:ℂ)=w := by simpa only [him,ofReal_zero,zero_mul,add_zero] using re_add_im w
    rw [←hwr,evenDensityPoisson_real]
    apply Function.notMem_support.mp
    intro h
    exact hw.2 ⟨him,hA (hsupport h)⟩
  have hfront : ∀w∈frontier (D.boundedDenjoyDomain R),max (evenDensityPoisson f w-ε) 0≤
      (realBoundarySet A).indicator (fun _=>(1:ℝ)) w := by
    classical
    intro w hw
    by_cases him : w.im=0
    · have hwr : (w.re:ℂ)=w := by simpa only [him,ofReal_zero,zero_mul,add_zero] using re_add_im w
      have hvalue : evenDensityPoisson f w=(f w.re:ℝ) := hwr ▸ evenDensityPoisson_real f w.re
      rw [hvalue]
      by_cases hwA : w.re∈A
      · rw [Set.indicator_of_mem (show w∈realBoundarySet A from ⟨him,hwA⟩)]
        exact max_le (by linarith [hf1 w.re]) (by norm_num)
      · have hfzero : (f w.re:ℝ)=0 := Function.notMem_support.mp (fun h=>hwA (hsupport h))
        rw [Set.indicator_of_notMem (show w∉realBoundarySet A from fun h=>hwA h.2),hfzero]
        exact max_le (by linarith) le_rfl
    · have hwΩ : w∉D.boundedDenjoyDomain R := (D.isOpen_boundedDenjoyDomain R).frontier_eq ▸ hw |>.2
      have hwcl : w∈closure (D.boundedDenjoyDomain R) := frontier_subset_closure hw
      have hnball : w∉ball (0:ℂ) R := fun h=>hwΩ ⟨h,fun hK=>him hK.1⟩
      have hdist : dist w (0:ℂ)=R := le_antisymm
        (mem_closedBall.mp (closure_mono sdiff_subset |>.trans closure_ball_subset_closedBall <| hwcl))
        (not_lt.mp hnball)
      have hval := houter w (mem_sphere.mpr hdist)
      rw [Set.indicator_of_notMem (show w∉realBoundarySet A from fun h=>him h.1)]
      exact max_le (sub_nonpos.mpr hval) le_rfl
  have hper := truncation_le_perron_indicator (D.isOpen_boundedDenjoyDomain R)
    (D.isBounded_boundedDenjoyDomain R) (continuous_evenDensityPoisson hf hf1)
    (evenDensityPoisson_harmonic_upper f) (evenDensityPoisson_harmonic_lower f) hreal hε hfront hz
  rw [evenDensityPoisson_upper hzim] at hper
  exact (le_max_left _ _).trans hper

#print axioms densityPoisson_sub_le_boundedDenjoyPerron

end Cantor.InverseSpectral.Realization.FiniteGapData
