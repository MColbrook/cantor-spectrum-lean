module

public import Cantor.InverseSpectral.HomogeneousPW.PerronBoundary
public import Cantor.InverseSpectral.HomogeneousPW.HarmonicComposition
public import Cantor.InverseSpectral.HomogeneousPW.BoundedPoissonBoundary

/-! # The genuine square pullback and its actual boundary density

Squaring maps the upper half-plane into the plane slit along the
nonnegative real axis. The sum of the actual exhausted allocations is
therefore harmonic after this pullback. Its canonical Poisson density
is nonnegative and is bounded by the allocation indicators on the bands
and by the overlap bound on the gaps. Allocation closures are retained
here; their finite boundary exceptions are removed in the mass estimate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology Filter
open scoped Topology BigOperators

theorem limit_finite_sum_le_indicators {J : Type*} [Fintype J] {l : Filter ℝ} [NeBot l]
    {F : J→ℝ→ℝ} {w : ℝ} {P : J→Prop} [DecidablePred P]
    (hbound : ∀j t,F j t≤1)
    (hzero : ∀j,¬P j→Tendsto (F j) l (𝓝 0))
    (hlim : Tendsto (fun t=>∑j,F j t) l (𝓝 w)) :
    w≤∑j,if P j then (1:ℝ) else 0 := by
  have hg : Tendsto (fun t=>∑j,if P j then (1:ℝ) else F j t) l
      (𝓝 (∑j,if P j then (1:ℝ) else 0)) := by
    apply tendsto_finsetSum
    intro j _
    by_cases hj : P j
    · simpa only [if_pos hj] using (tendsto_const_nhds : Tendsto (fun _ : ℝ=>(1:ℝ)) l (𝓝 1))
    · simpa only [if_neg hj] using hzero j hj
  apply le_of_tendsto_of_tendsto hlim hg
  apply Filter.Eventually.of_forall
  intro t
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : P j
  · simpa only [if_pos hj] using hbound j t
  · simp only [if_neg hj,le_refl]

end Cantor.InverseSpectral.HomogeneousPW

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology Filter
open Cantor.InverseSpectral.HomogeneousPW
open UpperHalfPlane (upperHalfPlaneSet)
open scoped Topology BigOperators

variable {N : ℕ} (D : FiniteGapData N)

def finiteOpenGaps : Set ℝ:=⋃j,Ioo (D.left j) (D.right j)

def squarePerronSum {J : Type*} [Fintype J] (R : ℝ) (A : J→Set ℝ) (z : ℂ) : ℝ:=
  ∑j,D.exhaustedDenjoyPerron R (A j) (z^2)

theorem square_mem_denjoy {z : ℂ} (hz : z∈upperHalfPlaneSet) : z^2∈D.complexFiniteBandsᶜ := by
  intro h
  have him : 0<z.im:=hz
  have hzero : (z^2).im=0:=h.1
  have hnonneg : 0≤(z^2).re:=h.2.1
  simp only [pow_two,Complex.mul_im,Complex.mul_re] at hzero hnonneg
  have hre : z.re=0:=by nlinarith
  rw [hre] at hnonneg
  nlinarith

theorem squarePerronSum_harmonic {J : Type*} [Fintype J] {R : ℝ} (hR : 0<R)
    (A : J→Set ℝ) (hAin : ∀j,realBoundarySet (A j)⊆ball (0:ℂ) R) :
    HarmonicOnNhd (D.squarePerronSum R A) upperHalfPlaneSet := by
  classical
  have hj (j : J) : HarmonicOnNhd (fun z=>D.exhaustedDenjoyPerron R (A j) (z^2)) upperHalfPlaneSet := by
    intro z hz
    exact harmonicAt_comp_analyticAt (D.exhaustedDenjoyPerron_harmonic hR (hAin j) _ (D.square_mem_denjoy hz))
      (by fun_prop)
  have hs (s : Finset J) : HarmonicOnNhd (fun z=>∑j∈s,D.exhaustedDenjoyPerron R (A j) (z^2)) upperHalfPlaneSet := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (harmonicOnNhd_const (0:ℝ) : HarmonicOnNhd (fun _ : ℂ=>(0:ℝ)) upperHalfPlaneSet)
    | @insert j s hjs ih =>
      convert (hj j).add ih using 1
      ext z
      simp only [Finset.sum_insert hjs,Pi.add_apply]
  exact hs Finset.univ

theorem exists_squarePerron_density {J : Type*} [Fintype J] {R : ℝ} (hR : 0<R)
    (A : J→Set ℝ) (hAin : ∀j,realBoundarySet (A j)⊆ball (0:ℂ) R)
    (hAb : ∀j,IsBounded (A j)) {L : ℝ} (hL : 0≤L)
    (hoverlap : ∀x:ℝ,(∑j,(A j).indicator (fun _=>(1:ℝ)) x)≤L) :
    ∃w : ℝ→ℝ,Measurable w ∧ (∀x,|w x|≤L) ∧
      (∀z∈upperHalfPlaneSet,D.squarePerronSum R A z=∫x,upperHalfPlanePoissonKernel z x*w x) ∧
      (∀ᵐx:ℝ,0≤w x ∧ w x≤
        (∑j,(closure (A j)).indicator (fun _=>(1:ℝ)) (x^2))+
          L*D.finiteOpenGaps.indicator (fun _=>(1:ℝ)) (x^2)) := by
  classical
  have hnonneg (z : ℂ) : 0≤D.squarePerronSum R A z:=
    Finset.sum_nonneg (fun j _=>D.exhaustedDenjoyPerron_nonneg R (A j) (z^2))
  have hbound (z : ℂ) : D.squarePerronSum R A z≤L:=
    D.exhaustedDenjoyPerron_sum_le hR A hAin hL hoverlap (z^2)
  obtain ⟨w,hwm,hwb,hrep,hvertical⟩:=exists_poisson_density_vertical
    (D.squarePerronSum_harmonic hR A hAin) (fun z _=>by rw [abs_of_nonneg (hnonneg z)]; exact hbound z)
  refine ⟨w,hwm,hwb,hrep,?_⟩
  filter_upwards [hvertical] with x hx
  refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hx
    (Filter.Eventually.of_forall (fun t=>hnonneg ((x:ℂ)+t*I))),?_⟩
  by_cases hxband : x^2∈D.finiteBands
  · have hnotgap : x^2∉D.finiteOpenGaps:=hxband.2
    rw [Set.indicator_of_notMem hnotgap,mul_zero,add_zero]
    have hlimsquare : Tendsto (fun t : ℝ=>((x:ℂ)+t*I)^2) (𝓝[>]0) (𝓝 ((x^2:ℝ):ℂ)) := by
      have hh : Tendsto (fun t : ℝ=>(x:ℂ)+t*I) (𝓝[>]0) (𝓝 (x:ℂ)) := by
        simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
          (tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).mul_const I)).mono_left nhdsWithin_le_nhds
      simpa only [Complex.ofReal_pow] using hh.pow 2
    have hlim0 (j : J) (hj : x^2∉closure (A j)) :
        Tendsto (fun t : ℝ=>D.exhaustedDenjoyPerron R (A j) (((x:ℂ)+t*I)^2)) (𝓝[>]0) (𝓝 0) :=
      (D.exhaustedDenjoyPerron_tendsto_zero (ξ:=((x^2:ℝ):ℂ)) (hAb j) ⟨Complex.ofReal_im (x^2),hxband⟩ (by simpa only [Complex.ofReal_re] using hj) R).comp hlimsquare
    simpa only [Set.indicator_apply] using limit_finite_sum_le_indicators
      (P:=fun j=>x^2∈closure (A j))
      (fun j t=>D.exhaustedDenjoyPerron_le_one R (A j) _) hlim0 hx
  · have hxgap : x^2∈D.finiteOpenGaps:=by
      by_contra hn
      apply hxband
      exact ⟨sq_nonneg x,hn⟩
    rw [Set.indicator_of_mem hxgap,mul_one]
    have hsum : 0≤∑j,(closure (A j)).indicator (fun _=>(1:ℝ)) (x^2):=
      Finset.sum_nonneg (fun j _=>Set.indicator_nonneg (fun _ _=>zero_le_one) _)
    have hwle : w x≤L:=(le_abs_self _).trans (hwb x)
    linarith

#print axioms squarePerronSum_harmonic
#print axioms exists_squarePerron_density

end Cantor.InverseSpectral.Realization.FiniteGapData
