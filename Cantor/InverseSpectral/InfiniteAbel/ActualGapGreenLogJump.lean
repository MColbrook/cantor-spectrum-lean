module

public import Cantor.InverseSpectral.InfiniteAbel.ActualGapGreenTransition
public import Cantor.InverseSpectral.InfiniteAbel.AdditiveSlitBranchTransition

/-! # Exact additive and half-exponential actual Green jumps

The logarithm itself has full one-sided limits and the exact contour
period. The integer pole term survives division by two, so no sign is
lost when constructing the genuine half-exponential source factors.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory UpperHalfPlane
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal ContDiff Laplacian

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
  (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
  (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
  (hden : ∀x∈E,∀r : ℝ,0<r → ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem harmonic_originalGreen_on_gap_sphere (k : ℕ) {p r : ℝ}
    (hp0 : 0≤p) (hr : r∈(enum k).carrier) (hpr : p≠r) :
    ∀z∈sphere (0 : ℂ) r,HarmonicAt (originalDenjoyGreen D p) z := by
  by_cases hp : p∈E
  · have hzero : originalDenjoyGreen D p=(fun _ : ℂ=>0) :=
      funext (fun z=>originalDenjoyGreen_zero_of_pole_mem enum D labels ha hb hmin hp z)
    rw [hzero]
    exact fun z _=>harmonicAt_const 0
  · have hden0 : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1) := by
      simpa only [mul_one,zero_sub,zero_add] using hden 0 hmin.1 1 zero_lt_one
    have hH := harmonicOnNhd_originalDenjoyGreen enum D labels ha hb hE hmin hU hk hden0
      (show (p : ℂ)∈(realCarrier E)ᶜ from fun h=>hp h.2)
    exact fun z hz=>hH z (sphere_gap_radius_avoids_carrier_pole hmin (enum k) hp0 hr hpr hz)

theorem exists_actual_gap_green_additive_jump (k : ℕ) {p r : ℝ}
    (hp0 : 0≤p) (hr : r∈(enum k).carrier) (hpr : p≠r) :
    let hden0 : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1) := by
      simpa only [mul_one,zero_sub,zero_add] using hden 0 hmin.1 1 zero_lt_one
    ∃a b : ℂ,
      Tendsto (negativeBaseGreenLog enum D labels ha hb hE hmin hU hk hden0 p hp0)
        (𝓝[upperHalfPlaneSet] (r : ℂ)) (𝓝 a) ∧
      Tendsto (negativeBaseGreenLog enum D labels ha hb hE hmin hU hk hden0 p hp0)
        (𝓝[{z : ℂ|z.im<0}] (r : ℂ)) (𝓝 b) ∧
      b-a=2*Real.pi*I*
        ((infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k (p : ℂ) : ℂ)+
          (if p<r then (1 : ℝ) else 0)-1) := by
  dsimp only []
  have hden0 : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1) := by
    simpa only [mul_one,zero_sub,zero_add] using hden 0 hmin.1 1 zero_lt_one
  have hL := negativeBaseGreenLog_spec enum D labels ha hb hE hmin hU hk hden0 p hp0
  obtain ⟨a,b,hplus,hminus,hperiod⟩ := exists_additive_slit_limits_and_period
    (lt_of_le_of_lt (hmin.2 (enum k).left_mem) hr.1)
    (harmonic_originalGreen_on_gap_sphere enum D labels ha hb hE hmin hU hk hk1 hden k hp0 hr hpr)
    hL.1 hL.2.1
  refine ⟨a,b,hplus,hminus,?_⟩
  rw [actual_green_circle_period_at_gap_radius_all_poles enum D labels ha hb hE hmin hU hk hk1 hden k hp0 hr hpr] at hperiod
  exact hperiod

theorem exists_actual_gap_green_half_jump (k : ℕ) {p r : ℝ}
    (hp0 : 0≤p) (hr : r∈(enum k).carrier) (hpr : p≠r) :
    let hden0 : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1) := by
      simpa only [mul_one,zero_sub,zero_add] using hden 0 hmin.1 1 zero_lt_one
    ∃a b : ℂ,a≠0 ∧ b≠0 ∧
      Tendsto (fun z=>Complex.exp (negativeBaseGreenLog enum D labels ha hb hE hmin hU hk hden0 p hp0 z/2))
        (𝓝[upperHalfPlaneSet] (r : ℂ)) (𝓝 a) ∧
      Tendsto (fun z=>Complex.exp (negativeBaseGreenLog enum D labels ha hb hE hmin hU hk hden0 p hp0 z/2))
        (𝓝[{z : ℂ|z.im<0}] (r : ℂ)) (𝓝 b) ∧
      b=a*Complex.exp (Real.pi*I*
        ((infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k (p : ℂ) : ℂ)+
          (if p<r then (1 : ℝ) else 0)-1)) := by
  dsimp only []
  obtain ⟨a,b,hplus,hminus,hperiod⟩ :=
    exists_actual_gap_green_additive_jump enum D labels ha hb hE hmin hU hk hk1 hden k hp0 hr hpr
  refine ⟨Complex.exp (a/2),Complex.exp (b/2),Complex.exp_ne_zero _,Complex.exp_ne_zero _,
    Complex.continuous_exp.continuousAt.tendsto.comp (hplus.div_const 2),
    Complex.continuous_exp.continuousAt.tendsto.comp (hminus.div_const 2),?_⟩
  have hbform : b/2=a/2+Real.pi*I*
      ((infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k (p : ℂ) : ℂ)+
        (if p<r then (1 : ℝ) else 0)-1) := by
    linear_combination hperiod/2
  rw [hbform,Complex.exp_add]

#print axioms harmonic_originalGreen_on_gap_sphere
#print axioms exists_actual_gap_green_additive_jump
#print axioms exists_actual_gap_green_half_jump

end Cantor.InverseSpectral.InfiniteAbel
