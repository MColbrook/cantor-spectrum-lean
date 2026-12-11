module

public import Cantor.InverseSpectral.Realization.Boundary.DensityBarrier
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

/-! # Actual boundary-density contraction by the maximum principle

The explicit logarithmic barrier supplies a strict contraction on an
inner ball. Comparison uses the canonical eventual-boundary maximum
principle; no continuity of the logarithmic potential on the spectral
boundary is assumed. The harmonic/subharmonic function and its actual
zero boundary limits are the inputs to this intermediate analytic lemma.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Set MeasureTheory Real Complex TauCeti InnerProductSpace Metric Bornology Filter
open Cantor.InverseSpectral.HomogeneousPW
open scoped Topology

def realCarrier (E : Set ℝ) : Set ℂ := {z | z.im=0 ∧ z.re∈E}

def localDenjoyDomain (E : Set ℝ) (c r : ℝ) : Set ℂ :=
  ball (c:ℂ) (8*r)\realCarrier E

theorem isClosed_realCarrier {E : Set ℝ} (hE : IsClosed E) : IsClosed (realCarrier E) :=
  (isClosed_eq Complex.continuous_im continuous_const).inter (hE.preimage Complex.continuous_re)

theorem isOpen_localDenjoyDomain {E : Set ℝ} (hE : IsClosed E) (c r : ℝ) :
    IsOpen (localDenjoyDomain E c r) := isOpen_ball.sdiff (isClosed_realCarrier hE)

theorem boundary_density_contraction {E A : Set ℝ} (hE : IsClosed E)
    (hA : MeasurableSet A) {c r kappa L : ℝ} (hr : 0<r) (hk : 0<kappa) (hk1 : kappa≤1)
    (hsub : A⊆E∩Icc (c-r) (c+r)) (hmass : kappa*r≤volume.real A)
    {M : ℂ→ℝ} (hM : SubharmonicOn M (localDenjoyDomain E c r)) (hL : 0≤L)
    (hbound : ∀z∈localDenjoyDomain E c r, M z≤L)
    (hzero : ∀ξ∈realCarrier E, Tendsto M (𝓝[localDenjoyDomain E c r] ξ) (𝓝 0))
    {z : ℂ} (hz : z∈localDenjoyDomain E c r) (hzinner : ‖z-(c:ℂ)‖≤r) :
    M z≤L*(1-Real.log 2/densityBarrierDenominator kappa) := by
  let Ω := localDenjoyDomain E c r
  let v : ℂ→ℝ := densityBarrier A r kappa
  let w : ℂ→ℝ := fun z => L*(1-v z)
  have hI : A⊆Icc (c-r) (c+r) := hsub.trans inter_subset_right
  have hb : IsBounded A := (isCompact_Icc : IsCompact (Icc (c-r) (c+r))).isBounded.subset hI
  have hΩ : IsOpen Ω := isOpen_localDenjoyDomain hE c r
  have hΩb : IsBounded Ω := isBounded_ball.subset sdiff_subset
  have hcarrier : closure A⊆E := hE.closure_subset_iff.mpr (hsub.trans inter_subset_left)
  have hv : HarmonicOnNhd v Ω := (densityBarrier_harmonic hA hb r kappa).mono (by
    intro q hq hqin
    obtain ⟨x,hx,rfl⟩ := hqin
    exact hq.2 ⟨by simp,by simpa only [Complex.ofReal_re] using hcarrier hx⟩)
  have hw : HarmonicOnNhd w Ω := by
    change HarmonicOnNhd (L • (fun z => 1-v z)) Ω
    exact ((harmonicOnNhd_const 1).sub hv).const_smul
  have hcomp : ∀q∈Ω, M q≤w q :=
    SubharmonicOn.le_of_forall_frontier_eventually_le hΩ hΩb hM hw.neg.subharmonicOn (by
      intro ξ hξ delta hdelta
      by_cases hξE : ξ∈realCarrier E
      · have hsmall : ∀ᶠq in 𝓝[Ω] ξ, M q<delta :=
          (tendsto_order.mp (hzero ξ hξE)).2 _ hdelta
        filter_upwards [hsmall] with q hq
        have hv1 := densityBarrier_le_one hA hr hk hk1 hI hmass q
        have hw0 : 0≤w q := mul_nonneg hL (sub_nonneg.mpr hv1)
        linarith
      · have hnot : ξ∉Ω := (hΩ.frontier_eq.subset hξ).2
        have hdist : 8*r≤‖ξ-(c:ℂ)‖ := by
          by_contra! hlt
          exact hnot ⟨by simpa only [mem_ball,dist_eq_norm] using hlt,hξE⟩
        have hnear : {q : ℂ | 5*r<‖q-(c:ℂ)‖}∈𝓝 ξ :=
          (isOpen_lt (f:=fun _ : ℂ => 5*r) (g:=fun q : ℂ => ‖q-(c:ℂ)‖)
            continuous_const (continuous_id.sub continuous_const).norm).mem_nhds (by
              change 5*r<‖ξ-(c:ℂ)‖
              linarith)
        filter_upwards [mem_nhdsWithin_of_mem_nhds hnear,self_mem_nhdsWithin] with q hq hqΩ
        have hv0 := densityBarrier_far_nonpos hA hr hk hk1 hI hmass hq.le
        have hbnd := hbound q hqΩ
        change M q≤L*(1-v q)+delta
        change v q≤0 at hv0
        nlinarith)
  exact (hcomp z hz).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (densityBarrier_inner_lower hA hr hk hk1 hI hmass hzinner) 1) hL)

#print axioms isClosed_realCarrier
#print axioms isOpen_localDenjoyDomain
#print axioms boundary_density_contraction

end Cantor.InverseSpectral.Realization.Boundary
