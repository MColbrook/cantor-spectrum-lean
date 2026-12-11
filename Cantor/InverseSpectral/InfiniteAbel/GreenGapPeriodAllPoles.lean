module

public import Cantor.InverseSpectral.InfiniteAbel.GreenGapPeriodAtRadius
public import Cantor.InverseSpectral.InfiniteAbel.OriginalGreenAllPoles

/-! # Common-radius periods include genuine spectral endpoints

An endpoint pole gives the literal zero Green potential. The already
proved carrier step values make the same exact period formula hold,
including its integer term. Thus endpoint divisor nodes do not require
an interior-node hypothesis.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Bornology Complex Filter InnerProductSpace Metric Set TauCeti MeasureTheory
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

theorem actual_green_circle_period_at_gap_radius_all_poles (k : ℕ) {p r : ℝ}
    (hp0 : 0≤p) (hr : r∈(enum k).carrier) (hpr : p≠r) :
    (∮z in C(0,r),complexGreenDifferential (originalDenjoyGreen D p) z)=
      2*Real.pi*I*((infiniteCoordinateFamily hE hmin hU enum D labels ha hb hk hk1 hden k (p : ℂ) : ℂ)+
        (if p<r then (1 : ℝ) else 0)-1) := by
  by_cases hp : p∈E
  · have hG : originalDenjoyGreen D p=(fun _ : ℂ=>0) :=
      funext (fun z=>originalDenjoyGreen_zero_of_pole_mem enum D labels ha hb hmin hp z)
    have hzero : (∮z in C(0,r),complexGreenDifferential (originalDenjoyGreen D p) z)=0 := by
      rw [hG]
      simp [complexGreenDifferential,circleIntegral]
    have htrace := infiniteCoordinateFamily_trace hE hmin hU enum D labels ha hb hk hk1 hden k
      (show (p : ℂ)∈realCarrier E from ⟨by simp,hp⟩)
    simp only [ofReal_re] at htrace
    rw [hzero,htrace]
    have hout : p≤(enum k).left ∨ (enum k).right≤p := by
      by_contra hn
      push_neg at hn
      exact (enum k).not_mem hn hp
    rcases hout with hleft|hright
    · have hnot : ¬(enum k).right≤p := by linarith [(enum k).left_lt_right]
      simp [hnot,hleft.trans_lt hr.1]
    · have hnot : ¬p<r := not_lt_of_ge ((hr.2.le).trans hright)
      simp [hright,hnot]
  · exact actual_green_circle_period_at_gap_radius enum D labels ha hb hE hmin hU hk hk1 hden
      k hp0 (fun h=>hp h.2) hr hpr

#print axioms actual_green_circle_period_at_gap_radius_all_poles

end Cantor.InverseSpectral.InfiniteAbel
