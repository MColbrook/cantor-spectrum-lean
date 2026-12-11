module

public import Cantor.InverseSpectral.InfiniteAbel.HarmonicRadialStep
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Actual Green circle periods are the literal Abel-coordinate characters

The contour lies inside the original Denjoy domain and avoids the actual
pole. Genuine radial Stokes and the proved step Green formula compute
its integral, including the integer contributed by the pole. Taking the
exponential removes precisely that integer. No character or period is
supplied as an assumption. Analytic continuation of Green factors and
the divisor-kernel evaluation theorem remain separate constructions.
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

theorem exists_actual_green_circle_period (k : ℕ) {p : ℝ} (hp0 : 0≤p)
    (hp : (p : ℂ)∈(realCarrier E)ᶜ) :
    ∃ r : ℝ, 0<r ∧ sphere (0 : ℂ) r ⊆ (realCarrier E)ᶜ \ {(p : ℂ)} ∧
      ∃ q : ℝ, (q=0 ∨ q=1) ∧
        (∮ z in C(0,r),complexGreenDifferential (originalDenjoyGreen D p) z) =
          2*Real.pi*I*((infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k (p : ℂ) : ℂ)+q-1) := by
  obtain ⟨alpha,beta,hal,hab,hbr,havoid⟩ := exists_inner_interval_avoiding_point (enum k).left_lt_right p
  have halpha : 0<alpha := lt_of_le_of_lt (hmin.2 (enum k).left_mem) hal
  let r : ℝ := (alpha+beta)/2
  have har : alpha<r := by dsimp [r]; linarith
  have hrb : r<beta := by dsimp [r]; linarith
  let chi : ℂ → ℝ := radialGapBump alpha beta halpha hab
  let omega : ℝ := infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k (p : ℂ)
  let J : ℝ := ∫ z, originalDenjoyGreen D p z*Δ chi z
  have hF : 1-omega=chi (p : ℂ)+(1/(2*Real.pi))*J :=
    actual_radial_step_green_formula enum D labels ha hb hE hmin hU hk hk1 hden k hal hab hbr hp0 hp havoid
  have hJ : J=(2*Real.pi)*(1-omega-chi (p : ℂ)) := by
    field_simp [Real.pi_ne_zero] at hF
    nlinarith
  have hH := originalGreen_harmonic_gap_annulus enum D labels ha hb hE hmin hU hk hk1 hden k hal hab hbr hp0 hp havoid
  have hC := radial_cutoff_green_stokes halpha hab har hrb hH
  have hq : chi (p : ℂ)=0 ∨ chi (p : ℂ)=1 := by
    rcases havoid with hpa | hbp
    · exact Or.inr (radialGapBump_one_left halpha hab hp0 hpa.le)
    · exact Or.inl (radialGapBump_zero_right halpha hab (by simpa only [Complex.ofReal_re] using hbp.le))
  refine ⟨r,halpha.trans har,?_,chi (p : ℂ),hq,?_⟩
  · intro z hz
    have hnorm : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right] using hz
    have hzA : z∈closedBall (0 : ℂ) beta \ ball 0 alpha :=
      ⟨by simpa only [mem_closedBall,dist_zero_right,hnorm] using hrb.le,
        by simpa only [mem_ball,dist_zero_right,hnorm,not_lt] using har.le⟩
    have hzE : z∈(realCarrier E)ᶜ := by
      intro hzcarrier
      have hzr : z=(z.re : ℂ) := Complex.ext (by simp) (by simp [hzcarrier.1])
      have hre : z.re=r := by
        rw [hzr,Complex.norm_real,Real.norm_of_nonneg (hmin.2 hzcarrier.2)] at hnorm
        exact hnorm
      exact (enum k).not_mem ⟨hal.trans (hre ▸ har),hre ▸ hrb.trans hbr⟩ hzcarrier.2
    refine ⟨hzE,?_⟩
    intro heq
    change z=(p : ℂ) at heq
    have hpr : p=r := by simpa only [heq,Complex.norm_real,Real.norm_of_nonneg hp0] using hnorm
    rcases havoid with hpa | hbp <;> linarith
  · change _ = 2*Real.pi*I*((omega : ℂ)+chi (p : ℂ)-1)
    change _ = -I*(J : ℂ) at hC
    rw [hC,hJ]
    push_cast
    ring

theorem exists_actual_green_circle_exponential (k : ℕ) {p : ℝ} (hp0 : 0≤p)
    (hp : (p : ℂ)∈(realCarrier E)ᶜ) :
    ∃ r : ℝ, 0<r ∧ sphere (0 : ℂ) r ⊆ (realCarrier E)ᶜ \ {(p : ℂ)} ∧
      Complex.exp (∮ z in C(0,r),complexGreenDifferential (originalDenjoyGreen D p) z) =
        Complex.exp (2*Real.pi*I*(infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k (p : ℂ) : ℂ)) := by
  obtain ⟨r,hr,hSphere,q,hq,hPeriod⟩ := exists_actual_green_circle_period enum D labels ha hb hE hmin hU hk hk1 hden k hp0 hp
  refine ⟨r,hr,hSphere,?_⟩
  rw [hPeriod]
  rcases hq with hq | hq
  · rw [hq]
    have harg (w : ℂ) : 2*Real.pi*I*(w+(0 : ℝ)-1)=2*Real.pi*I*w-(2*Real.pi*I) := by push_cast; ring
    rw [harg,Complex.exp_sub,Complex.exp_two_pi_mul_I,div_one]
  · rw [hq]
    congr 1
    push_cast
    ring

#print axioms exists_actual_green_circle_period
#print axioms exists_actual_green_circle_exponential

end Cantor.InverseSpectral.InfiniteAbel
