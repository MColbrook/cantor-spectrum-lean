module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import Mathlib.Analysis.Complex.RealDeriv

/-! # An actual smooth compact separator across a physical gap

The genuine smooth transition in the real coordinate is multiplied by
a genuine radial smooth bump. It is one on the nonnegative left ray,
zero on the right ray, lies in [0,1] and has compact support. At every
nonnegative real point outside the transition interval it is locally
constant on the plane, so its actual Laplacian vanishes nearby.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric Set TauCeti
open scoped Topology ContDiff Laplacian

def physicalGapBump (a : ℝ) (ha : 0 ≤ a) : ContDiffBump (0 : ℂ) :=
  ⟨a+1,a+2,by linarith,by linarith⟩

def physicalGapCutoff (a b : ℝ) (ha : 0 ≤ a) (z : ℂ) : ℝ :=
  physicalGapBump a ha z*(1-Real.smoothTransition ((z.re-a)/(b-a)))

theorem contDiff_physicalGapCutoff (a b : ℝ) (ha : 0 ≤ a) : ContDiff ℝ ∞ (physicalGapCutoff a b ha) := by
  have hs : ContDiff ℝ ∞ (fun z : ℂ => Real.smoothTransition ((z.re-a)/(b-a))) :=
    Real.smoothTransition.contDiff.comp ((Complex.reCLM.contDiff.sub contDiff_const).div_const (b-a))
  exact (physicalGapBump a ha).contDiff.mul (contDiff_const.sub hs)

theorem hasCompactSupport_physicalGapCutoff (a b : ℝ) (ha : 0 ≤ a) :
    HasCompactSupport (physicalGapCutoff a b ha) :=
  (physicalGapBump a ha).hasCompactSupport.mul_right

theorem physicalGapCutoff_zero_outside (a b : ℝ) (ha : 0 ≤ a) {z : ℂ} (hz : a+2 ≤ ‖z‖) :
    physicalGapCutoff a b ha z = 0 := by
  have hb : physicalGapBump a ha z = 0 := (physicalGapBump a ha).zero_of_le_dist (by
    simpa only [physicalGapBump,dist_zero_right] using hz)
  rw [physicalGapCutoff,hb,zero_mul]

theorem physicalGapCutoff_range (a b : ℝ) (ha : 0 ≤ a) (z : ℂ) :
    physicalGapCutoff a b ha z ∈ Icc 0 1 := by
  have hs0 := Real.smoothTransition.nonneg ((z.re-a)/(b-a))
  have hs1 := Real.smoothTransition.le_one ((z.re-a)/(b-a))
  have hb0 : 0 ≤ physicalGapBump a ha z := (physicalGapBump a ha).nonneg
  have hb1 : physicalGapBump a ha z ≤ 1 := (physicalGapBump a ha).le_one
  constructor
  · exact mul_nonneg hb0 (by linarith)
  · change physicalGapBump a ha z*(1-Real.smoothTransition ((z.re-a)/(b-a))) ≤ 1
    calc
      _ ≤ 1*(1-Real.smoothTransition ((z.re-a)/(b-a))) := mul_le_mul_of_nonneg_right hb1 (by linarith)
      _ ≤ 1 := by linarith

theorem physicalGapCutoff_one_left {a b x : ℝ} (ha : 0 ≤ a) (hab : a<b)
    (hx0 : 0 ≤ x) (hxa : x ≤ a) : physicalGapCutoff a b ha (x : ℂ) = 1 := by
  have hb : physicalGapBump a ha (x : ℂ)=1 := (physicalGapBump a ha).one_of_mem_closedBall (by
    rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg hx0]
    change x≤a+1
    linarith)
  have hs : Real.smoothTransition ((((x : ℂ).re)-a)/(b-a))=0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by simpa only [Complex.ofReal_re] using sub_nonpos.mpr hxa) (sub_nonneg.mpr hab.le))
  rw [physicalGapCutoff,hb,hs]
  norm_num

theorem physicalGapCutoff_zero_right {a b : ℝ} (ha : 0 ≤ a) (hab : a<b)
    {z : ℂ} (hzb : b≤z.re) : physicalGapCutoff a b ha z = 0 := by
  have hs : Real.smoothTransition ((z.re-a)/(b-a))=1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith))
  rw [physicalGapCutoff,hs,sub_self,mul_zero]

theorem physicalGapCutoff_eventually_constant {a b p : ℝ} (ha : 0 ≤ a) (hab : a<b)
    (hp0 : 0≤p) (hp : p<a ∨ b<p) :
    ∃ c : ℝ, physicalGapCutoff a b ha =ᶠ[𝓝 (p : ℂ)] (fun _ => c) := by
  rcases hp with hpa | hbp
  · refine ⟨1, ?_⟩
    have hre : ∀ᶠ z : ℂ in 𝓝 (p : ℂ), z.re<a :=
      Complex.continuous_re.continuousAt.eventually (gt_mem_nhds (by simpa only [Complex.ofReal_re] using hpa))
    have hnorm : ∀ᶠ z : ℂ in 𝓝 (p : ℂ), ‖z‖<a+1 :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds (by
        change ‖(p : ℂ)‖<a+1
        rw [Complex.norm_real,Real.norm_of_nonneg hp0]
        linarith))
    filter_upwards [hre,hnorm] with z hz hn
    have hb : physicalGapBump a ha z=1 := (physicalGapBump a ha).one_of_mem_closedBall (by
      rw [mem_closedBall,dist_zero_right]
      exact hn.le)
    have hs : Real.smoothTransition ((z.re-a)/(b-a))=0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.le) (sub_nonneg.mpr hab.le))
    simp only [physicalGapCutoff,hb,hs,sub_zero,mul_one]
  · refine ⟨0, ?_⟩
    have hre : ∀ᶠ z : ℂ in 𝓝 (p : ℂ), b<z.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by simpa only [Complex.ofReal_re] using hbp))
    filter_upwards [hre] with z hz
    exact physicalGapCutoff_zero_right ha hab hz.le

theorem physicalGapCutoff_laplacian_zero_near {a b p : ℝ} (ha : 0 ≤ a) (hab : a<b)
    (hp0 : 0≤p) (hp : p<a ∨ b<p) : ∀ᶠ z in 𝓝 (p : ℂ), Δ (physicalGapCutoff a b ha) z=0 := by
  obtain ⟨c,hc⟩ := physicalGapCutoff_eventually_constant ha hab hp0 hp
  filter_upwards [hc.eventually_nhds] with z hz
  have h := (laplacian_congr_nhds hz).self_of_nhds
  simpa only [laplacian_const,Pi.zero_apply] using h

theorem exists_inner_interval_avoiding_point {a b : ℝ} (hab : a<b) (p : ℝ) :
    ∃ alpha beta : ℝ, a<alpha ∧ alpha<beta ∧ beta<b ∧ (p<alpha ∨ beta<p) := by
  by_cases hp : p≤(a+b)/2
  · refine ⟨(a+3*b)/4,(a+7*b)/8,?_,?_,?_,Or.inl ?_⟩ <;> linarith
  · refine ⟨(7*a+b)/8,(3*a+b)/4,?_,?_,?_,Or.inr ?_⟩ <;> linarith

#print axioms contDiff_physicalGapCutoff
#print axioms hasCompactSupport_physicalGapCutoff
#print axioms physicalGapCutoff_zero_outside
#print axioms physicalGapCutoff_range
#print axioms physicalGapCutoff_one_left
#print axioms physicalGapCutoff_zero_right
#print axioms physicalGapCutoff_eventually_constant
#print axioms physicalGapCutoff_laplacian_zero_near
#print axioms exists_inner_interval_avoiding_point

end Cantor.InverseSpectral.InfiniteAbel
