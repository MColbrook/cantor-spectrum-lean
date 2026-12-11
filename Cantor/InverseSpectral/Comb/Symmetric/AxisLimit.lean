module

public import Cantor.InverseSpectral.Comb.Symmetric.KernelLimit
public import Cantor.InverseSpectral.Realization.Boundary.PickLimitOrder

/-! # The origin normalization follows from the actual full symmetric image

The genuine full-domain limit preserves the two quadrants. Its imaginary
axis therefore maps onto the whole positive imaginary axis. Continuity,
injectivity and the proved identity lower bound force this axis map to
tend to zero at its lower end. No uniform boundary extension of the
approximating family is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization Cantor.InverseSpectral.Realization.Boundary
open scoped Topology BigOperators ComplexConjugate

theorem tendsto_zero_of_positive_interval_bijection {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0)) (hi : InjOn f (Ioi 0))
    (hs : SurjOn f (Ioi 0) (Ioi 0))
    (hpos : MapsTo f (Ioi 0) (Ioi 0))
    (hlower : ∀y : ℝ,0<y → y≤f y) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  obtain ⟨delta,hdelta,hvalue⟩ := hs (show epsilon/2∈Ioi (0:ℝ) from half_pos hepsilon)
  filter_upwards [Ioo_mem_nhdsGT hdelta] with y hy
  have hsmall : f y < epsilon := by
    by_contra hn
    have hbig : epsilon ≤ f y := le_of_not_gt hn
    let Y : ℝ := max delta (f y)+1
    have hDY : delta ≤ Y := by dsimp only [Y];linarith [le_max_left delta (f y)]
    have hY : 0 < Y := hdelta.trans_le hDY
    have hfy : f y ≤ f Y := by
      have h := hlower Y hY
      dsimp only [Y] at h
      linarith [le_max_right delta (f y)]
    have hcont : ContinuousOn f (Icc delta Y) := hc.mono
      (fun x hx => hdelta.trans_le hx.1)
    have hmem : f y ∈ Icc (f delta) (f Y) := ⟨by rw [hvalue];linarith,hfy⟩
    obtain ⟨x,hx,hxvalue⟩ := intermediate_value_Icc hDY hcont hmem
    have heq : x = y := hi (hdelta.trans_le hx.1) hy.1 hxvalue
    rw [heq] at hx
    exact hy.2.not_ge hx.1
  simpa only [Real.dist_eq,sub_zero,abs_of_pos (hpos hy.1)] using hsmall

theorem pick_limit_re_pos_of_quadrant {k : ℕ → ℕ} (D : ∀n,FiniteGapData (k n))
    {F : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finitePickLift) F atTop upperHalfPlaneSet)
    (hinj : InjOn F upperHalfPlaneSet) {w : ℂ} (hr : 0 < w.re) (hi : 0 < w.im) :
    0 < (F w).re := by
  have hnonneg : 0 ≤ (F w).re := le_of_tendsto_of_tendsto tendsto_const_nhds (hconv.tendsto_at hi).re
    (Eventually.of_forall (fun n => ((D n).finitePickLift_re_pos_of_quadrant hr hi).le))
  apply lt_of_le_of_ne hnonneg
  intro heq
  have href := pick_limit_reflection D hconv hi
  have hval : F (-conj w)=F w := by
    rw [href]
    apply Complex.ext <;> simp [heq.symm]
  have he := hinj (by simpa using hi) hi hval
  have hre := congrArg Complex.re he
  simp only [Complex.neg_re,Complex.conj_re] at hre
  linarith

theorem pick_limit_re_neg_of_quadrant {k : ℕ → ℕ} (D : ∀n,FiniteGapData (k n))
    {F : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finitePickLift) F atTop upperHalfPlaneSet)
    (hinj : InjOn F upperHalfPlaneSet) {w : ℂ} (hr : w.re < 0) (hi : 0 < w.im) :
    (F w).re < 0 := by
  have h := pick_limit_re_pos_of_quadrant D hconv hinj
    (w := -conj w) (by simpa using hr) (by simpa using hi)
  rw [pick_limit_reflection D hconv hi] at h
  simpa only [Complex.neg_re,Complex.conj_re,neg_pos] using h

theorem pick_limit_axis_bijOn {J : Type*} (Q : Comb.Data J)
    {k : ℕ → ℕ} (D : ∀n,FiniteGapData (k n)) {F : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finitePickLift) F atTop upperHalfPlaneSet)
    (hbij : BijOn F upperHalfPlaneSet Q.symmetricDomain)
    (haxis : ∀y : ℝ,0<y → (F ((y:ℂ)*I)).re=0) :
    BijOn (fun y : ℝ => (F ((y:ℂ)*I)).im) (Ioi 0) (Ioi 0) := by
  refine ⟨fun y hy => (hbij.mapsTo (by simpa using hy)).1,?_,?_⟩
  · intro x hx y hy heq
    have hval : F ((x:ℂ)*I)=F ((y:ℂ)*I) :=
      Complex.ext ((haxis x hx).trans (haxis y hy).symm) heq
    have he := hbij.injOn (by simpa using hx) (by simpa using hy) hval
    simpa using congrArg Complex.im he
  · intro t ht
    obtain ⟨w,hw,hval⟩ := hbij.surjOn (Q.imaginary_mem_symmetricDomain ht)
    have hwr : w.re=0 := by
      rcases lt_trichotomy w.re 0 with hr | hr | hr
      · have h := pick_limit_re_neg_of_quadrant D hconv hbij.injOn hr hw
        rw [hval] at h
        simpa using h
      · exact hr
      · have h := pick_limit_re_pos_of_quadrant D hconv hbij.injOn hr hw
        rw [hval] at h
        simpa using h
    refine ⟨w.im,hw,?_⟩
    have hwval : (w.im:ℂ)*I=w := by apply Complex.ext <;> simp [hwr]
    change (F ((w.im:ℂ)*I)).im=t
    rw [hwval,hval]
    simp

theorem tendsto_pick_limit_axis_origin {J : Type*} (Q : Comb.Data J)
    {k : ℕ → ℕ} (D : ∀n,FiniteGapData (k n)) {F : ℂ → ℂ}
    (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finitePickLift) F atTop upperHalfPlaneSet)
    (hbij : BijOn F upperHalfPlaneSet Q.symmetricDomain)
    (hIm : ∀w∈upperHalfPlaneSet,w.im≤(F w).im)
    (haxis : ∀y : ℝ,0<y → (F ((y:ℂ)*I)).re=0) :
    Tendsto (fun y : ℝ => F ((y:ℂ)*I)) (𝓝[>] 0) (𝓝 0) := by
  have hb := pick_limit_axis_bijOn Q D hconv hbij haxis
  have hc : ContinuousOn (fun y : ℝ => (F ((y:ℂ)*I)).im) (Ioi 0) :=
    Complex.continuous_im.continuousOn.comp
      (hFd.continuousOn.comp (Complex.continuous_ofReal.mul_const I).continuousOn
        (fun y hy => by simpa using hy)) (fun _ _ => mem_univ _)
  have hlim := tendsto_zero_of_positive_interval_bijection hc hb.injOn hb.surjOn hb.mapsTo
    (fun y hy => by simpa using hIm ((y:ℂ)*I) (by simpa using hy))
  have hcomplex := ((Complex.continuous_ofReal.tendsto 0).comp hlim).mul_const I
  simp only [Complex.ofReal_zero,zero_mul] at hcomplex
  apply hcomplex.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  apply Complex.ext <;> simp [haxis y hy]

#print axioms tendsto_zero_of_positive_interval_bijection
#print axioms pick_limit_re_pos_of_quadrant
#print axioms pick_limit_re_neg_of_quadrant
#print axioms pick_limit_axis_bijOn
#print axioms tendsto_pick_limit_axis_origin

end Cantor.InverseSpectral.Comb
