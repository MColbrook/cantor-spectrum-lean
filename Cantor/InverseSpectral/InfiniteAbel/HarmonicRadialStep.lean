module

public import Cantor.InverseSpectral.InfiniteAbel.HarmonicStepGreenFormula
public import Cantor.InverseSpectral.InfiniteAbel.AnnularGreenStokes

/-! # The literal harmonic step coordinate with a radial separator

Every carrier point is on the nonnegative axis. A radial bump whose
transition lies strictly in a physical gap therefore has exactly the
desired step trace. Actual Dirichlet uniqueness and the independently
proved Green formula give its actual area flux.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory TopologicalSpace
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal ContDiff Laplacian

variable {E : Set ℝ} (enum : ℕ ≃ ComplementaryGap E)
  (D : ∀ n, FiniteGapData n) (labels : ∀ n, Fin n ≃ Fin n)
  (ha : ∀ n (j : Fin n), (D n).left (labels n j) = (enum j.val).left)
  (hb : ∀ n (j : Fin n), (D n).right (labels n j) = (enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0 < kappa) (hk1 : kappa ≤ 1)
  (hden : ∀ x ∈ E, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (kappa*r) ≤ volume (E ∩ Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem actual_radial_step_green_formula (k : ℕ) {alpha beta p : ℝ}
    (hal : (enum k).left<alpha) (hab : alpha<beta) (hbr : beta<(enum k).right)
    (hp0 : 0≤p) (hp : (p : ℂ)∈(realCarrier E)ᶜ) (havoid : p<alpha ∨ beta<p) :
    1-infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k (p : ℂ) =
      radialGapBump alpha beta (lt_of_le_of_lt (hmin.2 (enum k).left_mem) hal) hab (p : ℂ)+
        (1/(2*Real.pi))*(∫ z, originalDenjoyGreen D p z*
          Δ (radialGapBump alpha beta (lt_of_le_of_lt (hmin.2 (enum k).left_mem) hal) hab : ℂ → ℝ) z) := by
  have halpha : 0<alpha := lt_of_le_of_lt (hmin.2 (enum k).left_mem) hal
  let chi : ℂ → ℝ := radialGapBump alpha beta halpha hab
  let omega : ℂ → ℝ := infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k
  have hchi : ContDiff ℝ ∞ chi := (radialGapBump alpha beta halpha hab).contDiff
  have hchis : HasCompactSupport chi := (radialGapBump alpha beta halpha hab).hasCompactSupport
  have hOut : ∀ z : ℂ, beta≤‖z‖ → chi z=0 := fun z hz =>
    (radialGapBump alpha beta halpha hab).zero_of_le_dist (by simpa only [dist_zero_right,radialGapBump] using hz)
  have hcb : ∀ z,chi z∈Icc 0 1 := fun _ =>
    ⟨(radialGapBump alpha beta halpha hab).nonneg,(radialGapBump alpha beta halpha hab).le_one⟩
  have hnormp : ‖(p : ℂ)‖=p := by simp only [Complex.norm_real,Real.norm_of_nonneg hp0]
  obtain ⟨c,hc⟩ := radialGapBump_eventually_constant halpha hab (z := (p : ℂ)) (by simpa only [hnormp] using havoid)
  have hnear : ∀ᶠ z in 𝓝 (p : ℂ), Δ chi z=0 := by
    filter_upwards [hc.eventually_nhds] with z hz
    simpa only [laplacian_const,Pi.zero_apply] using (laplacian_congr_nhds hz).self_of_nhds
  have homega := infiniteHarmonicCoordinate_spec hE hmin hU enum D labels ha hb hk hk1 hden k
  have hLc : Continuous (fun z=>1-omega z) := continuous_const.sub homega.1
  have hLh : HarmonicOnNhd (fun z=>1-omega z) (realCarrier E)ᶜ := by
    convert! (harmonicOnNhd_const (1 : ℝ)).sub homega.2.1 using 1
  have hLb : ∀ z,1-omega z∈Icc 0 1 := by
    intro z
    have hw := homega.2.2.1 z
    constructor <;> change _ ≤ _ <;> dsimp only [omega,infiniteCoordinateFamily] at * <;> linarith [hw.1,hw.2]
  have hTrace : EqOn chi (fun z=>1-omega z) (realCarrier E) := by
    intro z hz
    have hzr : z=(z.re : ℂ) := Complex.ext (by simp) (by simp [hz.1])
    have hw : omega z=if (enum k).right≤z.re then 1 else 0 :=
      infiniteCoordinateFamily_trace hE hmin hU enum D labels ha hb hk hk1 hden k hz
    by_cases hright : (enum k).right≤z.re
    · have hcz : chi z=0 := radialGapBump_zero_right halpha hab (hbr.le.trans hright)
      simp only [hw,if_pos hright,hcz,sub_self]
    · have hleft : z.re≤(enum k).left := by
        by_contra hn
        exact (enum k).not_mem ⟨lt_of_not_ge hn,lt_of_not_ge hright⟩ hz.2
      have hcz : chi z=1 := by
        rw [hzr]
        exact radialGapBump_one_left halpha hab (hmin.2 hz.2) (hleft.trans hal.le)
      simp only [hw,if_neg hright,hcz,sub_zero]
  obtain ⟨H,hHc,hHb,hHh,hHt,hHinf,hFormula⟩ := exists_actual_physical_dirichlet_green_formula
    enum D labels ha hb hE hmin hU hk hk1 hden chi hchi hchis hOut zero_le_one hcb
  have hden0 : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using hden 0 hmin.1 1 (by norm_num)
  have hEq : H=(fun z=>1-omega z) := bounded_harmonic_eq_of_same_homogeneous_trace hE hmin.1 hk hden0
    hHc hLc hHh hLh hHb hLb (fun z hz => (hHt hz).trans (hTrace hz))
  have hF := hFormula p hp hnear
  rw [hEq] at hF
  exact hF

theorem originalGreen_harmonic_gap_annulus (k : ℕ) {alpha beta p : ℝ}
    (hal : (enum k).left<alpha) (hab : alpha<beta) (hbr : beta<(enum k).right)
    (hp0 : 0≤p) (hp : (p : ℂ)∈(realCarrier E)ᶜ) (havoid : p<alpha ∨ beta<p) :
    ∀ z∈closedBall (0 : ℂ) beta \ ball 0 alpha, HarmonicAt (originalDenjoyGreen D p) z := by
  have hden0 : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using hden 0 hmin.1 1 (by norm_num)
  have hG := harmonicOnNhd_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hden0 hp
  intro z hz
  have hza : alpha≤‖z‖ := by simpa only [mem_ball,dist_zero_right,not_lt] using hz.2
  have hzb : ‖z‖≤beta := by simpa only [mem_closedBall,dist_zero_right] using hz.1
  have hzE : z∈(realCarrier E)ᶜ := by
    intro hzcarrier
    have hzr : z=(z.re : ℂ) := Complex.ext (by simp) (by simp [hzcarrier.1])
    have hnorm : ‖z‖=z.re := by
      calc
        ‖z‖=‖(z.re : ℂ)‖ := congrArg norm hzr
        _=z.re := by rw [Complex.norm_real,Real.norm_of_nonneg (hmin.2 hzcarrier.2)]
    rw [hnorm] at hza hzb
    exact (enum k).not_mem ⟨hal.trans_le hza,hzb.trans_lt hbr⟩ hzcarrier.2
  have hzp : z≠(p : ℂ) := by
    intro heq
    have hnorm : ‖z‖=p := by rw [heq,Complex.norm_real,Real.norm_of_nonneg hp0]
    rw [hnorm] at hza hzb
    rcases havoid with hpa | hbp <;> linarith
  exact hG z ⟨hzE,hzp⟩

#print axioms actual_radial_step_green_formula
#print axioms originalGreen_harmonic_gap_annulus

end Cantor.InverseSpectral.InfiniteAbel
