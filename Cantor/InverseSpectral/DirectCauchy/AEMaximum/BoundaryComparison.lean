module

public import Cantor.InverseSpectral.DirectCauchy.AEMaximum.GreenGrowth

/-! # Bounded subharmonic comparison with genuine upper carrier traces

A harmonic H with trace one on the exceptional set controls that set.
An actual nonnegative harmonic Green barrier growing at planar infinity
controls the outer circle. Bounded-domain comparison uses eventual upper
trace bounds, without requiring continuity at carrier points or a value
at infinity. The Green coefficient is then sent to zero.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Bornology Complex Filter Metric Set TauCeti InnerProductSpace
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem bounded_subharmonic_le_exception_harmonic {K N : Set ℝ} (hK : IsClosed K)
    {u H g : ℂ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu : SubharmonicOn u (realCarrier K)ᶜ)
    (hub : ∀ z ∈ (realCarrier K)ᶜ, u z ≤ M)
    (hH : HarmonicOnNhd H (realCarrier K)ᶜ)
    (hH0 : ∀ z ∈ (realCarrier K)ᶜ, 0 ≤ H z)
    (hgc : Continuous g) (hgh : HarmonicOnNhd g (realCarrier K)ᶜ)
    (hg0 : ∀ z, 0 ≤ g z) (hgGrowth : Tendsto g (cobounded ℂ) atTop)
    (hbad : ∀ x ∈ K, x ∈ N →
      Tendsto H (𝓝[(realCarrier K)ᶜ] (x:ℂ)) (𝓝 1))
    (hgood : ∀ x ∈ K, x ∉ N → ∀ e : ℝ, 0 < e →
      ∀ᶠ z in 𝓝[(realCarrier K)ᶜ] (x:ℂ), u z ≤ e) :
    ∀ p ∈ (realCarrier K)ᶜ, u p ≤ M*H p := by
  intro p hp
  have hdelta (delta : ℝ) (hd : 0 < delta) : u p ≤ M*H p+delta*g p := by
    obtain ⟨R0, _, hR0⟩ :=
      (Filter.hasBasis_cobounded_norm (E:=ℂ)).mem_iff.mp
        (hgGrowth.eventually_ge_atTop (M/delta))
    let R : ℝ := max R0 (‖p‖+1)
    let D : Set ℂ := ball 0 R \ realCarrier K
    have hD : IsOpen D := isOpen_ball.sdiff (isClosed_realCarrier hK)
    have hsub : D ⊆ (realCarrier K)ᶜ := fun _ hz => hz.2
    have hpD : p ∈ D := ⟨mem_ball_zero_iff.mpr
      ((by linarith : ‖p‖ < ‖p‖+1).trans_le (le_max_right _ _)), hp⟩
    let W : ℂ → ℝ := fun z => M*H z+delta*g z
    have hWh : HarmonicOnNhd W (realCarrier K)ᶜ := by
      exact hH.const_smul.add hgh.const_smul
    apply SubharmonicOn.le_of_forall_frontier_eventually_le hD
      (isBounded_ball.subset sdiff_subset) (hu.mono hsub)
      (hWh.neg.subharmonicOn.mono hsub) ?_ p hpD
    intro xi hxi e he
    by_cases hxiK : xi ∈ realCarrier K
    · have hreal : (xi.re:ℂ) = xi := by apply Complex.ext <;> simp [hxiK.1]
      by_cases hxiN : xi.re ∈ N
      · have ht := (hbad xi.re hxiK.2 hxiN).const_mul M
        rw [hreal, mul_one] at ht
        have hn := ht.eventually (lt_mem_nhds (show M-e < M by linarith))
        filter_upwards [hn.filter_mono (nhdsWithin_mono xi hsub), self_mem_nhdsWithin] with z hz hzD
        have huM := hub z (hsub hzD)
        have hgnn := mul_nonneg hd.le (hg0 z)
        change u z ≤ M*H z+delta*g z+e
        linarith
      · have hn := hgood xi.re hxiK.2 hxiN e he
        rw [hreal] at hn
        filter_upwards [hn.filter_mono (nhdsWithin_mono xi hsub), self_mem_nhdsWithin] with z hz hzD
        have hHnn := mul_nonneg hM (hH0 z (hsub hzD))
        have hgnn := mul_nonneg hd.le (hg0 z)
        change u z ≤ M*H z+delta*g z+e
        linarith
    · have hnot : xi ∉ D := (hD.frontier_eq.subset hxi).2
      have hRxi : R ≤ ‖xi‖ := by
        by_contra hn
        exact hnot ⟨mem_ball_zero_iff.mpr (lt_of_not_ge hn), hxiK⟩
      have hlarge : M ≤ delta*g xi := by
        have ht := hR0 ((le_max_left R0 (‖p‖+1)).trans hRxi)
        exact (div_le_iff₀ hd).mp ht |>.trans_eq (mul_comm _ _)
      have ht : Tendsto (fun z => delta*g z) (𝓝[D] xi) (𝓝 (delta*g xi)) :=
        ((continuous_const.mul hgc).tendsto xi).mono_left nhdsWithin_le_nhds
      have hn := ht.eventually (lt_mem_nhds (show M-e < delta*g xi by linarith))
      filter_upwards [hn, self_mem_nhdsWithin] with z hz hzD
      have huM := hub z (hsub hzD)
      have hHnn := mul_nonneg hM (hH0 z (hsub hzD))
      change u z ≤ M*H z+delta*g z+e
      linarith
  have ht : Tendsto (fun delta : ℝ => M*H p+delta*g p) (𝓝[>] 0) (𝓝 (M*H p)) := by
    have hid : Tendsto (fun delta : ℝ => delta) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul,add_zero] using
      (tendsto_const_nhds (x:=M*H p)).add (hid.mul_const (g p))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with delta hd
  exact hdelta delta hd

#print axioms bounded_subharmonic_le_exception_harmonic

end Cantor.InverseSpectral.DirectCauchy
