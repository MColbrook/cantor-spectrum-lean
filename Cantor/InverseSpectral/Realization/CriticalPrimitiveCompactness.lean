module

public import Cantor.InverseSpectral.Realization.CriticalAnalyticLimit
public import Cantor.InverseSpectral.CriticalPrimitiveBounds
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-! # Constructed compactness of the actual finite critical primitives

The physical gap budget bounds every actual primitive on compact subsets
of the upper half-plane. The canonical Montel selection theorem constructs
a holomorphic subsequential limit; no normal-family or limit assumption is
introduced. Primitives are normalized at `I` throughout this module.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization

open Complex Filter Set UpperHalfPlane TauCeti
open scoped BigOperators Topology

theorem finite_gap_prefix_budget (D : ∀n, FiniteGapData n) (labels : ∀n, Fin n≃Fin n)
    (a b : ℕ→ℝ)
    (ha : ∀n (j : Fin n), (D n).left (labels n j)=a j.val)
    (hb : ∀n (j : Fin n), (D n).right (labels n j)=b j.val)
    (hab : ∀j, a j≤b j) (hs : Summable (fun j => b j-a j)) (n : ℕ) :
    (∑j : Fin n, ((D n).right j-(D n).left j))≤∑'j, (b j-a j) := by
  rw [← (labels n).sum_comp (fun j : Fin n => (D n).right j-(D n).left j)]
  simp only [ha,hb]
  change (∑j : Fin n, (fun m => b m-a m) j.val)≤_
  calc
    (∑j : Fin n, (fun m => b m-a m) j.val) = ∑j∈Finset.range n, (b j-a j) :=
      Fin.sum_univ_eq_sum_range (fun j => b j-a j) n
    _ ≤ ∑'j, (b j-a j) := hs.sum_le_tsum (Finset.range n) (fun j _ => sub_nonneg.mpr (hab j))

theorem isLocallyBoundedOn_quasimomentumPrimitive {k : ℕ→ℕ}
    (D : ∀n, FiniteGapData (k n)) {G : ℝ}
    (hG : ∀n, (∑j : Fin (k n), ((D n).right j-(D n).left j))≤G) :
    IsLocallyBoundedOn (fun n => (D n).quasimomentumPrimitive) upperHalfPlaneSet := by
  rw [isLocallyBoundedOn_def]
  intro K hKsub hK
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0,fun _ _ hz => False.elim hz⟩
  obtain ⟨z0,hz0,hmin⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
  obtain ⟨z1,hz1,hmax⟩ := hK.exists_isMaxOn hne
    ((continuous_id.sub continuous_const).norm.continuousOn : ContinuousOn (fun z : ℂ => ‖z-I‖) K)
  let delta : ℝ := min z0.im 1
  have hd : 0<delta := lt_min (hKsub hz0) (by norm_num)
  let C : ℝ := Real.exp (G/(2*delta))/(2*Real.sqrt delta)
  have hC : 0≤C := by dsimp only [C]; positivity
  refine ⟨C*‖z1-I‖,fun n z hz => ?_⟩
  have hzlower : delta≤z.im := (min_le_left _ _).trans (hmin hz)
  exact ((D n).norm_quasimomentumPrimitive_le (hG n) hd (min_le_right _ _) hzlower).trans
    (mul_le_mul_of_nonneg_left (hmax hz) hC)

theorem exists_quasimomentumPrimitive_limit {k : ℕ→ℕ}
    (D : ∀n, FiniteGapData (k n)) {G : ℝ}
    (hG : ∀n, (∑j : Fin (k n), ((D n).right j-(D n).left j))≤G) :
    ∃s : ℕ→ℕ, ∃F : ℂ→ℂ, StrictMono s ∧
      DifferentiableOn ℂ F upperHalfPlaneSet ∧
      TendstoLocallyUniformlyOn (fun n => (D (s n)).quasimomentumPrimitive) F atTop upperHalfPlaneSet ∧
      F I=0 := by
  obtain ⟨s,F,hs,hF,hconv⟩ := montel isOpen_upperHalfPlaneSet
    (fun n => (D n).differentiableOn_quasimomentumPrimitive)
    (isLocallyBoundedOn_quasimomentumPrimitive D hG)
  refine ⟨s,F,hs,hF,hconv,?_⟩
  have hi : I∈upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hzero : Tendsto (fun n => (D (s n)).quasimomentumPrimitive I) atTop (𝓝 (0 : ℂ)) := by
    simpa only [FiniteGapData.quasimomentumPrimitive_I] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  exact tendsto_nhds_unique (hconv.tendsto_at hi) hzero

#print axioms finite_gap_prefix_budget
#print axioms isLocallyBoundedOn_quasimomentumPrimitive
#print axioms exists_quasimomentumPrimitive_limit

end Cantor.InverseSpectral.Realization
