module

public import Cantor.InverseSpectral.Realization.Boundary.OriginalCombApproximationMap
public import Cantor.InverseSpectral.Comb.CorrectedApproximation.PrefixSelection
public import Cantor.InverseSpectral.Comb.VaryingFinite.LimitBudget

/-! # The original spectral prefixes construct budgeted corrected finite combs

For each fixed number of retained original gaps, the actual finite
selection theorem constructs corrected finite data in every sufficiently
large original prefix. Both actual slit-coordinate limits have already
been proved. The genuine varying-comb physical limit therefore retains
the complete original gap budget. No map, endpoint, origin or physical
budget limit is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly
open scoped Topology BigOperators

def relabeledCombPrefix (Pi : Comb.Data ℕ) (labels : ∀n,Fin n≃Fin n) (N : ℕ) :
    Comb.Data (Fin N) where
  position j := Pi.position ((labels N).symm j).val
  height j := Pi.height ((labels N).symm j).val
  position_pos j := Pi.position_pos _
  position_injective := fun i j heq => (labels N).symm.injective
    (Fin.ext (Pi.position_injective heq))
  height_nonneg j := Pi.height_nonneg _
  height_summable := (hasSum_fintype _).summable

theorem exists_budgeted_corrected_prefix_of_actual_limits {E : Set ℝ}
    (enum : ℕ≃ComplementaryGap E) (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
    (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
    {G : ℝ} (hG : ∀n,(∑j : Fin n,((D n).right j-(D n).left j))≤G)
    {s : ℕ→ℕ} (hs : StrictMono s) (Pi : Comb.Data ℕ)
    (hbase : ∀j,Tendsto (fun n => extendedSlitBase D labels (s n) j) atTop (𝓝 (Pi.position j)))
    (hheight : ∀j,Tendsto (fun n => extendedSlitHeight enum D labels (s n) j) atTop (𝓝 (Pi.height j)))
    (hpositive : ∀j,0<Pi.height j) (N : ℕ) :
    ∃K : FiniteGapData N,
      (∀j,K.finiteSlitBase j=Pi.position ((labels N).symm j).val) ∧
      (∀j,K.finiteSlitHeight j=Pi.height ((labels N).symm j).val) ∧
      BijOn K.finiteQuasimomentumExtension upperHalfPlaneSet (relabeledCombPrefix Pi labels N).domain ∧
      (∑j : Fin N,(K.right j-K.left j))≤G := by
  classical
  have hNM (n : ℕ) : N≤s (n+N) := (Nat.le_add_left N n).trans (hs.id_le _)
  choose K hKb hKh hKg using fun n => Comb.exists_actual_budgeted_corrected_prefix D labels
    (fun j => (enum j).left) ha hG (hNM n)
  have hshift : Tendsto (fun n : ℕ => n+N) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    exact hn.trans (Nat.le_add_right n N)
  have hposlim (j : Fin N) : Tendsto (fun n => (K n).finiteSlitBase j) atTop
      (𝓝 ((relabeledCombPrefix Pi labels N).position j)) := by
    apply ((hbase ((labels N).symm j).val).comp hshift).congr'
    filter_upwards with n
    dsimp only [Function.comp_def]
    have hj : ((labels N).symm j).val<s (n+N) := ((labels N).symm j).isLt.trans_le (hNM n)
    rw [extendedSlitBase_eq D labels hj,hKb n j]
    rfl
  have hheightlim (j : Fin N) : Tendsto (fun n => (K n).finiteSlitHeight j) atTop
      (𝓝 ((relabeledCombPrefix Pi labels N).height j)) := by
    apply ((hheight ((labels N).symm j).val).comp hshift).congr'
    filter_upwards with n
    dsimp only [Function.comp_def]
    have hj : ((labels N).symm j).val<s (n+N) := ((labels N).symm j).isLt.trans_le (hNM n)
    rw [extendedSlitHeight_eq enum D labels hj,hKh n j]
    rfl
  exact Comb.exists_actual_finite_comb_with_budget_from_varying_sources K
    (relabeledCombPrefix Pi labels N) hKg hposlim hheightlim (fun j => hpositive _)

#print axioms relabeledCombPrefix
#print axioms exists_budgeted_corrected_prefix_of_actual_limits

end Cantor.InverseSpectral.Realization.Boundary
