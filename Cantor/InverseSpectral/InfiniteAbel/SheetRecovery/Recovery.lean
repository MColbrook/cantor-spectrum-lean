module

public import Cantor.InverseSpectral.InfiniteAbel.SheetRecovery.NodeSheet

/-! # Genuine recovery of the complete divisor, including endpoint circles

Equal physical nodes determine the cosines. Interior sheet detection
determines the sine signs; at endpoints the sine is already zero.
The actual angle-circle identification then recovers each divisor
coordinate. Proportional cut norms are a supporting input supplied by
the separate reproducing argument, not an Abel injectivity premise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.InverseSpectral.InfiniteAbel

open Set

theorem angle_eq_of_gapNode_eq_and_interior_sheet {a b : ℝ} (hab : a<b)
    {theta psi : Real.Angle} (hnodes : gapNode a b theta=gapNode a b psi)
    (hsheet : gapNode a b theta∈Ioo a b → (0≤theta.sin ↔ 0≤psi.sin)) : theta=psi := by
  have hcos : theta.cos=psi.cos := by
    have hm : (b-a)*theta.cos=(b-a)*psi.cos := by
      rw [←gapNode_trace a b theta,←gapNode_trace a b psi,hnodes]
    exact mul_left_cancel₀ (sub_ne_zero.mpr hab.ne') hm
  have hsq : theta.sin^2=psi.sin^2 := by
    have ht := Real.Angle.cos_sq_add_sin_sq theta
    have hp := Real.Angle.cos_sq_add_sin_sq psi
    rw [hcos] at ht
    linarith
  have hsin : theta.sin=psi.sin := by
    by_cases hz : theta.sin=0
    · have hpz : psi.sin^2=0 := by rw [←hsq,hz,zero_pow (by norm_num : (2:ℕ)≠0)]
      rw [hz,sq_eq_zero_iff.mp hpz]
    · have hcoslo : -1<theta.cos := by
        nlinarith [Real.Angle.cos_sq_add_sin_sq theta,sq_pos_of_ne_zero hz]
      have hcoshi : theta.cos<1 := by
        nlinarith [Real.Angle.cos_sq_add_sin_sq theta,sq_pos_of_ne_zero hz]
      have hnode : gapNode a b theta∈Ioo a b := by
        have h1 := mul_pos (sub_pos.mpr hab) (by linarith : 0<1-theta.cos)
        have h2 := mul_pos (sub_pos.mpr hab) (by linarith : 0<1+theta.cos)
        dsimp only [gapNode]
        constructor <;> nlinarith
      have hs := hsheet hnode
      by_cases hp : 0≤theta.sin
      · have hq := hs.mp hp
        nlinarith
      · have hn := lt_of_not_ge hp
        have hq : psi.sin<0 := lt_of_not_ge (fun hh => hp (hs.mpr hh))
        nlinarith
  have h := @Real.Angle.cos_sin_inj theta.toReal psi.toReal
    (by simpa only [Real.Angle.cos_toReal] using hcos)
    (by simpa only [Real.Angle.sin_toReal] using hsin)
  simpa only [Real.Angle.coe_toReal] using h

#print axioms angle_eq_of_gapNode_eq_and_interior_sheet

end Cantor.InverseSpectral.InfiniteAbel

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Complex Set
open Cantor.Operators Cantor.MainAssembly Cantor.InverseSpectral.Realization.Boundary
open Cantor.InverseSpectral.InfiniteAbel

variable {E : Set ℝ} (d : OriginalCorrectedData E)
  (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)

theorem divisors_eq_of_nodes_and_proportional_source_norms
    (hgap : Summable (fun g : ComplementaryGap E => g.width))
    (theta psi : Divisors ℕ) {A : ℝ} (hA : 0<A)
    (hcut : ∀z : ℂ,z∉realRay 0 →
      ‖d.sourceKernelBranch hE hmin hU theta z‖^2=A*‖d.sourceKernelBranch hE hmin hU psi z‖^2)
    (hnodes : ∀j,gapNode (d.enumeration j).left (d.enumeration j).right (theta j)=
      gapNode (d.enumeration j).left (d.enumeration j).right (psi j)) : theta=psi := by
  funext k
  apply angle_eq_of_gapNode_eq_and_interior_sheet (d.enumeration k).left_lt_right (hnodes k)
  intro hx
  exact d.same_source_sheet_of_nodes_and_proportional_norms hE hmin hU hgap theta psi hA hcut hnodes k hx

#print axioms divisors_eq_of_nodes_and_proportional_source_norms

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
