module

public import Cantor.InverseSpectral.Realization.Boundary.Contraction

/-! # Genuine bounded Dirichlet uniqueness on a Denjoy domain

A bounded positive-Lebesgue subset of the actual real boundary supplies
a literal logarithmic-potential barrier. Its proved lower bound makes it
nonnegative everywhere, and its actual logarithmic growth dominates the
outer circle in bounded maximum-principle comparisons. No limit at
infinity, harmonic-measure representation or DCT is assumed.

Attribution: the logarithmic integral, its bathtub lower bound and genuine
harmonicity reuse the separate checked `HomogeneousPW` development; the
comparison uses canonical TauCeti's eventual-frontier maximum principle.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.InverseSpectral.HomogeneousPW Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

def dirichletInfinityBarrier (A : Set ℝ) (z : ℂ) : ℝ :=
  boundaryLogPotential A z-Real.log (volume.real A/2)+1

theorem dirichletInfinityBarrier_nonneg {A : Set ℝ} (hA : MeasurableSet A)
    (hb : IsBounded A) (hm : 0<volume.real A) (z : ℂ) :
    0≤dirichletInfinityBarrier A z := by
  have h := boundaryLogPotential_lower hA hb hm z
  dsimp only [dirichletInfinityBarrier]
  linarith

theorem harmonicOnNhd_dirichletInfinityBarrier {E A : Set ℝ} (hE : IsClosed E)
    (hA : MeasurableSet A) (hb : IsBounded A) (hsub : A⊆E) :
    HarmonicOnNhd (dirichletInfinityBarrier A) (realCarrier E)ᶜ := by
  have hpot := (boundaryLogPotential_harmonic hA hb).mono (show
      (realCarrier E)ᶜ⊆(Complex.ofReal '' closure A)ᶜ from by
    intro z hz hzin
    obtain ⟨x,hx,rfl⟩ := hzin
    exact hz ⟨by simp,hE.closure_subset_iff.mpr hsub hx⟩)
  exact (hpot.sub (harmonicOnNhd_const (Real.log (volume.real A/2)))).add (harmonicOnNhd_const 1)

theorem dirichletInfinityBarrier_proper {A : Set ℝ} (hA : MeasurableSet A)
    (hb : IsBounded A) (hm : 0<volume.real A) (L : ℝ) :
    ∃R : ℝ,∀z : ℂ,R≤‖z‖ → L≤dirichletInfinityBarrier A z := by
  obtain ⟨M,hM⟩ := hb.exists_norm_le
  let B : ℝ := Real.exp (L+Real.log (volume.real A/2)-1)
  have hB : 0<B := Real.exp_pos _
  refine ⟨M+B,fun z hz=>?_⟩
  have hdist : ∀x∈A,B≤‖z-(x:ℂ)‖ := by
    intro x hx
    have hxn : ‖(x:ℂ)‖≤M := by simpa only [Complex.norm_real] using hM x hx
    linarith [norm_sub_norm_le z (x:ℂ)]
  have hlog := log_lower_le_boundaryLogPotential hA hb hm hB hdist
  rw [show Real.log B=L+Real.log (volume.real A/2)-1 by exact Real.log_exp _] at hlog
  dsimp only [dirichletInfinityBarrier]
  linarith

theorem bounded_subharmonic_nonpos_of_zero_denjoy_trace {E A : Set ℝ}
    (hE : IsClosed E) (hA : MeasurableSet A) (hb : IsBounded A)
    (hm : 0<volume.real A) (hsub : A⊆E) {u : ℂ→ℝ}
    (hu : SubharmonicOn u (realCarrier E)ᶜ) {M : ℝ} (hM : 0≤M)
    (hbound : ∀z∈(realCarrier E)ᶜ,u z≤M)
    (hzero : ∀ξ∈realCarrier E,Tendsto u (𝓝[(realCarrier E)ᶜ] ξ) (𝓝 0)) :
    ∀z∈(realCarrier E)ᶜ,u z≤0 := by
  intro z hz
  by_contra hneg
  have hpos : 0<u z := lt_of_not_ge hneg
  let g : ℂ→ℝ := dirichletInfinityBarrier A
  have hg0 : ∀w,0≤g w := dirichletInfinityBarrier_nonneg hA hb hm
  have hg := harmonicOnNhd_dirichletInfinityBarrier hE hA hb hsub
  let epsilon : ℝ := u z/(2*(g z+1))
  have hepsilon : 0<epsilon := div_pos hpos (by nlinarith [hg0 z])
  obtain ⟨R,hR⟩ := dirichletInfinityBarrier_proper hA hb hm (M/epsilon)
  let S : ℝ := max (R+1) (‖z‖+1)
  let Ω : Set ℂ := ball 0 S\realCarrier E
  have hΩ : IsOpen Ω := isOpen_ball.sdiff (isClosed_realCarrier hE)
  have hΩb : IsBounded Ω := isBounded_ball.subset sdiff_subset
  have hinc : Ω⊆(realCarrier E)ᶜ := fun _ hw=>hw.2
  have hzΩ : z∈Ω := ⟨by
    rw [mem_ball,dist_zero_right]
    exact lt_of_lt_of_le (by linarith : ‖z‖<‖z‖+1) (le_max_right _ _),hz⟩
  have hw : HarmonicOnNhd (fun w=>epsilon*g w) Ω := by
    convert! (hg.mono hinc).const_smul (c:=epsilon) using 1
  have hcomp : ∀w∈Ω,u w≤epsilon*g w :=
    SubharmonicOn.le_of_forall_frontier_eventually_le hΩ hΩb (hu.mono hinc) hw.neg.subharmonicOn (by
      intro ξ hξ delta hdelta
      by_cases hξE : ξ∈realCarrier E
      · have ht := (hzero ξ hξE).mono_left (nhdsWithin_mono _ hinc)
        have hsmall := (tendsto_order.mp ht).2 delta hdelta
        filter_upwards [hsmall] with w hw
        have hnonneg : 0≤epsilon*g w := mul_nonneg hepsilon.le (hg0 w)
        linarith
      · have hnot : ξ∉Ω := (hΩ.frontier_eq.subset hξ).2
        have hnorm : S≤‖ξ‖ := by
          by_contra! hlt
          exact hnot ⟨by simpa only [mem_ball,dist_zero_right] using hlt,hξE⟩
        have hlarge : R<‖ξ‖ := by have hS:=le_max_left (R+1) (‖z‖+1);linarith
        have hnear : ∀ᶠw : ℂ in 𝓝 ξ,R≤‖w‖ :=
          (continuous_norm.continuousAt.tendsto.eventually_const_lt hlarge).mono (fun _ hw=>hw.le)
        filter_upwards [mem_nhdsWithin_of_mem_nhds hnear,self_mem_nhdsWithin] with w hw hwΩ
        have hbar : M≤epsilon*g w := by
          have h := hR w hw
          change M/epsilon≤g w at h
          exact (div_le_iff₀ hepsilon).mp h |>.trans_eq (mul_comm _ _)
        have hub := hbound w (hinc hwΩ)
        linarith)
  have hle := hcomp z hzΩ
  have hscale : epsilon*(g z+1)=u z/2 := by
    dsimp [epsilon]
    field_simp [show g z+1≠0 by linarith [hg0 z],show 1+g z≠0 by linarith [hg0 z]] <;> ring
  linarith

theorem bounded_harmonic_zero_of_zero_denjoy_trace {E A : Set ℝ}
    (hE : IsClosed E) (hA : MeasurableSet A) (hb : IsBounded A)
    (hm : 0<volume.real A) (hsub : A⊆E) {u : ℂ→ℝ}
    (hu : HarmonicOnNhd u (realCarrier E)ᶜ) {M : ℝ} (hM : 0≤M)
    (hbound : ∀z∈(realCarrier E)ᶜ,|u z|≤M)
    (hzero : ∀ξ∈realCarrier E,Tendsto u (𝓝[(realCarrier E)ᶜ] ξ) (𝓝 0)) :
    ∀z∈(realCarrier E)ᶜ,u z=0 := by
  have hupper := bounded_subharmonic_nonpos_of_zero_denjoy_trace hE hA hb hm hsub
    hu.subharmonicOn hM (fun z hz=>(le_abs_self (u z)).trans (hbound z hz)) hzero
  have hlower := bounded_subharmonic_nonpos_of_zero_denjoy_trace hE hA hb hm hsub
    hu.neg.subharmonicOn hM (fun z hz=>by
      change -u z≤M
      exact (neg_le_abs (u z)).trans (hbound z hz)) (fun ξ hξ=>by
        have hn := (hzero ξ hξ).neg
        rw [neg_zero] at hn
        convert! hn using 1)
  intro z hz
  have hlo := hlower z hz
  change -u z≤0 at hlo
  linarith [hupper z hz]

#print axioms dirichletInfinityBarrier_nonneg
#print axioms harmonicOnNhd_dirichletInfinityBarrier
#print axioms dirichletInfinityBarrier_proper
#print axioms bounded_subharmonic_nonpos_of_zero_denjoy_trace
#print axioms bounded_harmonic_zero_of_zero_denjoy_trace

end Cantor.InverseSpectral.InfiniteAbel
