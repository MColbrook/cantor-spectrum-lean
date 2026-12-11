module

public import Cantor.InverseSpectral.InfiniteAbel.GreenCirclePeriods

/-! # Exact Green periods at any common gap radius

The original radial Green identity applies to every radius in a selected
gap which avoids the actual pole. Its integer term is exactly the pole's
membership in the inner disc. Unlike a pole-dependent existential
radius, this form permits one actual contour for a full divisor tail.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal ContDiff Laplacian

theorem exists_interval_around_avoiding_point {a b p r : ℝ}
    (har : a<r) (hrb : r<b) (hpr : p≠r) :
    ∃alpha beta : ℝ,a<alpha ∧ alpha<r ∧ r<beta ∧ beta<b ∧ (p<alpha ∨ beta<p) := by
  rcases lt_or_gt_of_ne hpr with h|h
  · have hm : max a p<r := max_lt har h
    refine ⟨(max a p+r)/2,(r+b)/2,?_,?_,?_,?_,Or.inl ?_⟩
    · linarith [le_max_left a p]
    · linarith
    · linarith
    · linarith
    · linarith [le_max_right a p]
  · have hm : r<min b p := lt_min hrb h
    refine ⟨(a+r)/2,(r+min b p)/2,?_,?_,?_,?_,Or.inr ?_⟩
    · linarith
    · linarith
    · linarith
    · linarith [min_le_left b p]
    · linarith [min_le_right b p]

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
  (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
  (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
  (hden : ∀x∈E,∀r : ℝ,0<r → ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))

include ha hb hE hmin hU hk hk1 hden

theorem actual_green_circle_period_at_gap_radius (k : ℕ) {p r : ℝ}
    (hp0 : 0≤p) (hp : (p : ℂ)∈(realCarrier E)ᶜ)
    (hr : r∈(enum k).carrier) (hpr : p≠r) :
    (∮z in C(0,r),complexGreenDifferential (originalDenjoyGreen D p) z)=
      2*Real.pi*I*((infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k (p : ℂ) : ℂ)+
        (if p<r then (1 : ℝ) else 0)-1) := by
  obtain ⟨alpha,beta,hal,har,hrb,hbr,havoid⟩ := exists_interval_around_avoiding_point hr.1 hr.2 hpr
  have halpha : 0<alpha := lt_of_le_of_lt (hmin.2 (enum k).left_mem) hal
  have hab : alpha<beta := har.trans hrb
  let chi : ℂ→ℝ := radialGapBump alpha beta halpha hab
  let omega : ℝ := infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k (p : ℂ)
  let J : ℝ := ∫z,originalDenjoyGreen D p z*Δ chi z
  have hF : 1-omega=chi (p : ℂ)+(1/(2*Real.pi))*J :=
    actual_radial_step_green_formula enum D labels ha hb hE hmin hU hk hk1 hden
      k hal hab hbr hp0 hp havoid
  have hJ : J=(2*Real.pi)*(1-omega-chi (p : ℂ)) := by
    field_simp [Real.pi_ne_zero] at hF
    nlinarith
  have hH := originalGreen_harmonic_gap_annulus enum D labels ha hb hE hmin hU hk hk1 hden
    k hal hab hbr hp0 hp havoid
  have hC := radial_cutoff_green_stokes halpha hab har hrb hH
  have hchi : chi (p : ℂ)=(if p<r then (1 : ℝ) else 0) := by
    rcases havoid with hpa|hbp
    · rw [if_pos (hpa.trans har)]
      exact radialGapBump_one_left halpha hab hp0 hpa.le
    · rw [if_neg (not_lt_of_ge (hrb.trans hbp).le)]
      exact radialGapBump_zero_right halpha hab (by simpa only [ofReal_re] using hbp.le)
  change _=2*Real.pi*I*((omega : ℂ)+(if p<r then (1 : ℝ) else 0)-1)
  change _= -I*(J : ℂ) at hC
  rw [hC,hJ,hchi]
  push_cast
  ring

#print axioms exists_interval_around_avoiding_point
#print axioms actual_green_circle_period_at_gap_radius

end Cantor.InverseSpectral.InfiniteAbel
