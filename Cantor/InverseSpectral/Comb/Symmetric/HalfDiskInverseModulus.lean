module

public import Cantor.InverseSpectral.Comb.HalfDiskRemovable
public import Mathlib.Topology.ExtendFrom

/-! # A genuine uniform inverse modulus at an open slit side

Actual real upper limits construct the punctured boundary extension.
Schwarz reflection and bounded removal construct a full-disc map. Its
proved Schwarz estimate gives a linear modulus at the actual centre
value. The centre value is identified by its genuine one-sided limit.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric
open scoped Topology

theorem mem_closure_openHalfDisk {R : ℝ} {z : ℂ}
    (hn : ‖z‖<R) (hi : 0≤z.im) :
    z∈closure {w : ℂ|‖w‖<R ∧ 0<w.im} := by
  apply Metric.mem_closure_iff.mpr
  intro epsilon hepsilon
  let a : ℝ := min (R-‖z‖) epsilon/2
  have ha : 0<a := half_pos (lt_min (sub_pos.mpr hn) hepsilon)
  have hnorm : ‖(a:ℂ)*I‖=a := by simp [abs_of_pos ha]
  have hnz : ‖z+(a:ℂ)*I‖<R := by
    have ht := norm_add_le z ((a:ℂ)*I)
    rw [hnorm] at ht
    have hm := min_le_left (R-‖z‖) epsilon
    dsimp only [a] at ht
    linarith
  have hdist : ‖(a:ℂ)*I‖<epsilon := by
    rw [hnorm]
    have hm := min_le_right (R-‖z‖) epsilon
    dsimp only [a]
    linarith
  refine ⟨z+(a:ℂ)*I,⟨hnz,?_⟩,?_⟩
  · simp only [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re]
    linarith
  · simpa only [dist_eq_norm,sub_add_cancel_left,norm_neg] using hdist

theorem exists_halfDisk_axis_extension {f : ℂ → ℂ} {R M : ℝ}
    (hfd : DifferentiableOn ℂ f {z : ℂ|‖z‖<R ∧ 0<z.im})
    (haxis : ∀z : ℂ,‖z‖<R → z≠0 → z.im=0 →
      ∃v : ℝ,Tendsto f (𝓝[{w : ℂ|‖w‖<R ∧ 0<w.im}] z) (𝓝 (v:ℂ)))
    (hbound : ∀z : ℂ,‖z‖<R → 0<z.im → ‖f z‖≤M) :
    ∃F : ℂ → ℂ,ContinuousOn F {z : ℂ|‖z‖<R ∧ 0≤z.im ∧ z≠0} ∧
      DifferentiableOn ℂ F {z : ℂ|‖z‖<R ∧ 0<z.im} ∧
      EqOn F f {z : ℂ|‖z‖<R ∧ 0<z.im} ∧
      (∀z : ℂ,‖z‖<R → z≠0 → z.im=0 → (F z).im=0) ∧
      (∀z : ℂ,‖z‖<R → 0≤z.im → z≠0 → ‖F z‖≤M) := by
  let U : Set ℂ := {z | ‖z‖<R ∧ 0<z.im}
  let F := extendFrom U f
  have hclosure (z : ℂ) (hz : ‖z‖<R ∧ 0≤z.im ∧ z≠0) : z∈closure U :=
    mem_closure_openHalfDisk hz.1 hz.2.1
  have hopen : IsOpen U :=
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hlim (z : ℂ) (hz : ‖z‖<R ∧ 0≤z.im ∧ z≠0) :
      ∃v : ℂ,Tendsto f (𝓝[U] z) (𝓝 v) := by
    by_cases hzi : z.im=0
    · obtain ⟨v,hv⟩ := haxis z hz.1 hz.2.2 hzi
      exact ⟨v,hv⟩
    · have hp : z∈U := ⟨hz.1,lt_of_le_of_ne hz.2.1 (Ne.symm hzi)⟩
      exact ⟨f z,(hfd.differentiableAt (hopen.mem_nhds hp)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds⟩
  have hEq : EqOn F f U := fun z hz => extendFrom_extends hfd.continuousOn z hz
  refine ⟨F,continuousOn_extendFrom hclosure hlim,hfd.congr hEq,hEq,?_,?_⟩
  · intro z hz hz0 hzi
    obtain ⟨v,hv⟩ := haxis z hz hz0 hzi
    have hF : F z=(v:ℂ) := extendFrom_eq (hclosure z ⟨hz,hzi.ge,hz0⟩) hv
    rw [hF]
    exact Complex.ofReal_im v
  · intro z hz hzi hz0
    obtain ⟨v,hv⟩ := hlim z ⟨hz,hzi,hz0⟩
    haveI : (𝓝[U] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hclosure z ⟨hz,hzi,hz0⟩)
    have hF : F z=v := extendFrom_eq (hclosure z ⟨hz,hzi,hz0⟩) hv
    rw [hF]
    apply le_of_tendsto hv.norm
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hbound w hw.1 hw.2

theorem halfDisk_inverse_modulus_of_actual_limit {f : ℂ → ℂ} {R M : ℝ} {v : ℂ}
    (hR : 0<R)
    (hfd : DifferentiableOn ℂ f {z : ℂ|‖z‖<R ∧ 0<z.im})
    (haxis : ∀z : ℂ,‖z‖<R → z≠0 → z.im=0 →
      ∃v : ℝ,Tendsto f (𝓝[{w : ℂ|‖w‖<R ∧ 0<w.im}] z) (𝓝 (v:ℂ)))
    (hbound : ∀z : ℂ,‖z‖<R → 0<z.im → ‖f z‖≤M)
    (hlim : Tendsto f (𝓝[{w : ℂ|‖w‖<R ∧ 0<w.im}] (0:ℂ)) (𝓝 v)) :
    ∀z : ℂ,‖z‖<R → 0<z.im → ‖f z-v‖≤(2*M/R)*‖z‖ := by
  obtain ⟨F,hFc,hFd,hEq,hreal,hb⟩ := exists_halfDisk_axis_extension hfd haxis hbound
  obtain ⟨g,hgd,hgb,hge,hmod⟩ := exists_bounded_halfDisk_extension hR hFc hFd hreal hb
  have hUzero : (0:ℂ)∈closure {w : ℂ|‖w‖<R ∧ 0<w.im} :=
    mem_closure_openHalfDisk (by simpa using hR) le_rfl
  haveI : (𝓝[{w : ℂ|‖w‖<R ∧ 0<w.im}] (0:ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hUzero
  have hgzero : g 0=v := by
    have hgcont := (hgd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).continuousAt
    have hgt : Tendsto g (𝓝[{w : ℂ|‖w‖<R ∧ 0<w.im}] (0:ℂ)) (𝓝 (g 0)) :=
      hgcont.tendsto.mono_left nhdsWithin_le_nhds
    apply tendsto_nhds_unique hgt
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z≠0 := by intro he;rw [he,Complex.zero_im] at hz;exact lt_irrefl _ hz.2
    exact ((hge ⟨hz.1,hz.2.le,hz0⟩).trans (hEq hz)).symm
  intro z hz hzi
  have hz0 : z≠0 := by intro he;rw [he,Complex.zero_im] at hzi;exact lt_irrefl _ hzi
  have heq : g z=f z := (hge ⟨hz,hzi.le,hz0⟩).trans (hEq ⟨hz,hzi⟩)
  simpa only [heq,hgzero] using hmod z (show z∈ball (0:ℂ) R by simpa using hz)

#print axioms mem_closure_openHalfDisk
#print axioms exists_halfDisk_axis_extension
#print axioms halfDisk_inverse_modulus_of_actual_limit

end Cantor.InverseSpectral.Comb
