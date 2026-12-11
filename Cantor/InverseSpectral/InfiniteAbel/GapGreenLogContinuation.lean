module

public import Cantor.InverseSpectral.InfiniteAbel.GapDiscGeometry

/-! # Actual common-disc continuation for all other-gap Green logarithms

One genuine gap disc works simultaneously for every other gap and every
divisor angle, including spectral endpoints. Actual harmonic conjugation
with an upper-half-disc base value constructs each continuation and
proves its exact agreement with the normalized slit logarithm.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace Metric MeasureTheory Set TauCeti UpperHalfPlane
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

theorem exists_upper_point_real_disc (x : ℝ) {r : ℝ} (hr : 0<r) :
    (ball (x : ℂ) r∩upperHalfPlaneSet).Nonempty := by
  let z : ℂ := (x : ℂ)+(r/2 : ℝ)*I
  refine ⟨z,?_,?_⟩
  · rw [mem_ball,dist_eq_norm]
    have heq : z-(x : ℂ)=(r/2 : ℝ)*I := by dsimp only [z];ring
    rw [heq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<r/2)]
    linarith
  · change 0<z.im
    simp only [z,add_im,ofReal_im,zero_add,mul_I_im,ofReal_re]
    linarith

theorem exists_common_gap_greenLog_continuations {E : Set ℝ}
    (enum : ℕ≃ComplementaryGap E) (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
    (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
    (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    {kappa : ℝ} (hk : 0<kappa) (hden : ENNReal.ofReal kappa≤volume (E∩Ioo (-1) 1))
    (k : ℕ) {x : ℝ} (hx : x∈(enum k).carrier) :
    ∃r : ℝ,0<r ∧ ball (x : ℂ) r⊆(realCarrier E)ᶜ ∧
      ∀j : ℕ,j≠k → ∀p : ℝ,∀hp : p∈Icc (enum j).left (enum j).right,
      ∃A : ℂ→ℂ,AnalyticOnNhd ℂ A (ball (x : ℂ) r) ∧
        (∀z∈ball (x : ℂ) r,(A z).re= -originalDenjoyGreen D p z) ∧
        EqOn A (negativeBaseGreenLog enum D labels ha hb hE hmin hU hk hden p
          ((hmin.2 (enum j).left_mem).trans hp.1)) (ball (x : ℂ) r∩upperHalfPlaneSet) := by
  obtain ⟨r,hr,hdisc,havoid⟩ := exists_gap_disc_avoiding_other_nodes (enum k) hx
  obtain ⟨z0,hz0⟩ := exists_upper_point_real_disc x hr
  refine ⟨r,hr,hdisc,fun j hj p hp=>?_⟩
  have hne : enum j≠enum k := fun heq=>hj (enum.injective heq)
  have hG := harmonic_originalGreen_on_node_free_disc enum D labels ha hb hE hmin hU hk hden
    hdisc (havoid (enum j) hne p hp)
  have hL := negativeBaseGreenLog_spec enum D labels ha hb hE hmin hU hk hden p
    ((hmin.2 (enum j).left_mem).trans hp.1)
  have hCut {z : ℂ} (hz : z∈ball (x : ℂ) r∩upperHalfPlaneSet) : z∉realRay 0 := by
    intro h
    exact (ne_of_gt hz.2) h.1
  obtain ⟨A,hA,hAr,hA0,hEq⟩ := exists_matching_disc_greenLog hG
    (fun z hz=>hL.1 z (hCut hz)) (fun z hz=>hL.2.1 z (hCut hz)) hz0
  exact ⟨A,hA,hAr,hEq⟩

#print axioms exists_upper_point_real_disc
#print axioms exists_common_gap_greenLog_continuations

end Cantor.InverseSpectral.InfiniteAbel
