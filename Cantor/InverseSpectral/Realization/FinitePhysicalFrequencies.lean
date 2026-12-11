module

public import Cantor.InverseSpectral.Realization.AbelianBandConstants
public import Cantor.InverseSpectral.Realization.AbelianBoundaryEnds

/-! # Exact physical frequencies of the actual finite comb

The actual boundary primitive is constant on all spectral bands. Its true
gap increments telescope; the actual logarithmic infinity jump is exactly
pi in the top Abelian row and zero in every other row. This proves the
bilinear identity between the actual period matrix and actual slit bases.
No period/frequency identity is supplied as a hypothesis.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Complex Filter Set
open scoped BigOperators Topology

variable {N : ℕ} (D : FiniteGapData N)

theorem physical_frequency_period_identity (i : Fin N) :
    (∑j : Fin N,D.periodMatrix i j*(D.criticalGapSign j*D.finiteSlitBase j))=
      if i.val+1=N then 2*Real.pi else 0 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨v,hplus,hminus⟩ := D.exists_abelianBilinear_boundary_end_limits i.isLt
    have hinit := D.abelianBilinear_initial_band_constant i.val
    have hplusConst : Tendsto (fun x : ℝ=>(D.abelianBilinearBoundary i.val x).im) atTop
        (𝓝 (D.abelianBilinearBoundary i.val (D.right (Fin.last n))).im) := by
      apply (tendsto_const_nhds : Tendsto (fun _ : ℝ=>
        (D.abelianBilinearBoundary i.val (D.right (Fin.last n))).im) atTop _).congr'
      filter_upwards [eventually_ge_atTop (D.right (Fin.last n))] with x hx
      exact (D.abelianBilinear_final_band_constant i.val (Fin.last n) (fun k=>Fin.le_last k) hx).symm
    have hminusConst : Tendsto (fun x : ℝ=>(D.abelianBilinearBoundary i.val x).im) atBot
        (𝓝 (D.abelianBilinearBoundary i.val (D.left 0)).im) := by
      apply (tendsto_const_nhds : Tendsto (fun _ : ℝ=>
        (D.abelianBilinearBoundary i.val (D.left 0)).im) atBot _).congr'
      filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
      exact hinit.trans (D.abelianBilinearBoundary_im_eq_of_negative i.val hx le_rfl)
    have hv := tendsto_nhds_unique hplus hplusConst
    have hm := tendsto_nhds_unique hminus hminusConst
    have hsum := D.sum_abelianBilinear_gap_increments i.val
    have hterms : (∑j : Fin (n+1),((D.abelianBilinearBoundary i.val (D.right j)).im -
        (D.abelianBilinearBoundary i.val (D.left j)).im))=
          -(∑j : Fin (n+1),D.periodMatrix i j*(D.criticalGapSign j*D.finiteSlitBase j))/2 := by
      calc
        _ = ∑j : Fin (n+1),-(D.periodMatrix i j*(D.criticalGapSign j*D.finiteSlitBase j))/2 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [D.abelianBilinear_gap_period i j]
          ring
        _ = _ := by rw [←Finset.sum_div,Finset.sum_neg_distrib]
    have htotal := hterms.symm.trans hsum
    by_cases htop : i.val+1=n+1
    · simp only [ite_eq_left htop] at hm ⊢
      linarith
    · simp only [ite_eq_right htop] at hm ⊢
      linarith

#print axioms physical_frequency_period_identity

end Cantor.InverseSpectral.Realization.FiniteGapData
