module

public import Cantor.InverseSpectral.Comb.MovingEvaluation
import all TauCeti.Analysis.Complex.Conformal.ExtremalFamily

/-! # Kernel convergence: genuine subsequential conformal bijections

The domain is the open connected intersection of decreasing domains.
Inverse limits avoid every omitted point by Hurwitz. Passing both inverse
identities through locally uniform convergence then proves surjectivity.
No assertion of surjectivity or injectivity of a limit is an assumption.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Metric Filter TauCeti
open scoped Topology ComplexOrder

theorem locallyUniform_subsequence {F : ℕ→ℂ→ℂ} {g : ℂ→ℂ} {Ω : Set ℂ}
    (h : TendstoLocallyUniformlyOn F g atTop Ω) {φ : ℕ→ℕ}
    (hφ : Tendsto φ atTop atTop) :
    TendstoLocallyUniformlyOn (fun n => F (φ n)) g atTop Ω := by
  intro v hv x hx
  obtain ⟨t,ht,he⟩ := h v hv x hx
  exact ⟨t,ht,hφ.eventually he⟩

theorem bijective_limit_of_inverse_limit
    {U : ℕ→Set ℂ} {f : ℕ→ℂ→ℂ} {z0 : ℂ} {Ω : Set ℂ}
    (hU : ∀ n, IsOpen (U n)) (hanti : Antitone U)
    (hf : ∀ n, IsNormalizedRiemannMapOn (f n) (U n) z0)
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hΩeq : Ω=⋂ n, U n)
    {φ : ℕ→ℕ} (hφ : StrictMono φ) {H : ℂ→ℂ}
    (hH : IsPointedDiscInjectionOn H (ball 0 1) 0)
    (hHconv : TendstoLocallyUniformlyOn (fun n => inverseDiscChart U f (φ n)) H atTop
      (ball 0 1)) :
    ∃ (ψ : ℕ→ℕ) (F : ℂ→ℂ), StrictMono ψ ∧ DifferentiableOn ℂ F Ω ∧
      BijOn F Ω (ball 0 1) ∧ F z0=0 ∧
      TendstoLocallyUniformlyOn (fun n => f (φ (ψ n))) F atTop Ω := by
  have hsub : ∀ n, Ω⊆U n := by
    intro n z hz
    exact mem_iInter.mp (hΩeq ▸ hz) n
  have hz0 : z0∈Ω := by rw [hΩeq];exact mem_iInter.mpr (fun n => (hf n).base_mem)
  have hfd : ∀ n, DifferentiableOn ℂ (f (φ n)) Ω :=
    fun n => (hf (φ n)).differentiableOn.mono (hsub (φ n))
  have hb : IsLocallyBoundedOn (fun n => f (φ n)) Ω :=
    isLocallyBoundedOn_of_forall_norm_le (fun n z hz =>
      (hf (φ n)).isPointedDiscInjectionOn.norm_le_one (hsub (φ n) hz))
  obtain ⟨ψ,F,hψ,hFd,hFconv⟩ := montel hΩ hfd hb
  have hF0 : F z0=0 := tendsto_nhds_unique (hFconv.tendsto_at hz0)
    (by simpa only [(hf _).map_base] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0)))
  have hFle : ∀ z∈Ω, ‖F z‖≤1 := fun z hz => le_of_tendsto (hFconv.tendsto_at hz).norm
    (Eventually.of_forall (fun n =>
      (hf (φ (ψ n))).isPointedDiscInjectionOn.norm_le_one (hsub (φ (ψ n)) hz)))
  have hFm : MapsTo F Ω (ball 0 1) :=
    TauCeti.mapsTo_ball_of_forall_norm_le_one hΩ hconn hFd hFle hz0 hF0
  let g := inverseChart (U 0) (f 0) ∘ H
  have hgm : MapsTo g (ball 0 1) Ω := by
    rw [hΩeq]
    exact inverse_limit_mapsTo_intersection hU hanti hf hφ hH hHconv
  have hHsub := locallyUniform_subsequence hHconv hψ.tendsto_atTop
  have hHc : ∀ z∈ball (0:ℂ) 1, ContinuousAt H z :=
    fun z hz => ((hH.differentiableOn z hz).differentiableAt
      (isOpen_ball.mem_nhds hz)).continuousAt
  have hleft : LeftInvOn g F Ω := by
    intro z hz
    have hlim := tendsto_moving_evaluation isOpen_ball hHsub (hFm hz)
      (hHc _ (hFm hz)) (hFconv.tendsto_at hz)
    have hid : ∀ n, inverseDiscChart U f (φ (ψ n)) (f (φ (ψ n)) z)=f 0 z := by
      intro n
      change f 0 (Function.invFunOn (f (φ (ψ n))) (U (φ (ψ n)))
        (f (φ (ψ n)) z))=f 0 z
      rw [(hf _).injOn.leftInvOn_invFunOn (hsub _ hz)]
    have he : H (F z)=f 0 z := tendsto_nhds_unique hlim
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (hid n).symm)))
    change inverseChart (U 0) (f 0) (H (F z))=z
    rw [he]
    exact (hf 0).injOn.leftInvOn_invFunOn (hsub 0 hz)
  have hright : RightInvOn g F (ball 0 1) := by
    intro w hw
    let u : ℕ→ℂ := fun n => inverseChart (U (φ (ψ n))) (f (φ (ψ n))) w
    have hv : Tendsto (fun n => inverseDiscChart U f (φ (ψ n)) w) atTop (𝓝 (H w)) :=
      hHsub.tendsto_at hw
    have hici := ((inverseChart_differentiableOn (hU 0) (hf 0) (H w)
      (hH.mapsTo hw)).differentiableAt
      (isOpen_ball.mem_nhds (hH.mapsTo hw))).continuousAt
    have hu : Tendsto u atTop (𝓝 (g w)) := by
      have hv' := hici.tendsto.comp hv
      apply hv'.congr'
      exact Eventually.of_forall (fun n => (hf 0).injOn.leftInvOn_invFunOn
        (hanti (Nat.zero_le (φ (ψ n))) (inverseChart_mapsTo (hf _) hw)))
    have hlim := tendsto_moving_evaluation hΩ hFconv (hgm hw)
      (((hFd _ (hgm hw)).differentiableAt (hΩ.mem_nhds (hgm hw))).continuousAt) hu
    have hid : ∀ n, f (φ (ψ n)) (u n)=w :=
      fun n => (hf _).surjOn.rightInvOn_invFunOn hw
    exact tendsto_nhds_unique hlim
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (hid n).symm)))
  refine ⟨ψ,F,hψ,hFd,⟨hFm,?_,?_⟩,hF0,hFconv⟩
  · intro a ha b hb heq
    exact (hleft ha).symm.trans ((congrArg g heq).trans (hleft hb))
  · intro w hw
    exact ⟨g w,hgm hw,hright hw⟩

#print axioms locallyUniform_subsequence
#print axioms bijective_limit_of_inverse_limit

end Cantor.InverseSpectral.Comb
