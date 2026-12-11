module

public import Cantor.InverseSpectral.HomogeneousPW.SquarePerronBound
public import Cantor.InverseSpectral.HomogeneousPW.ActualPerronAllocation
public import Cantor.MainAssembly.OriginalGapAllocation

/-! # The uniform negative-axis estimate for the actual critical allocations

Only the actual finite-band homogeneity and the finite total gap budget
are inputs. The allocation, harmonic exhaustion and boundary-mass bound
are the constructed objects of the preceding modules.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.HomogeneousPW

open Set MeasureTheory Complex Metric Bornology
open scoped BigOperators

theorem exists_common_perron_base {J : Type*} [Fintype J] (A : J→Set ℝ)
    (hAb : ∀j,IsBounded (A j)) :
    ∃R:ℝ,0<R ∧ ∀j,realBoundarySet (A j)⊆ball (0:ℂ) R := by
  let K : Set ℂ:=⋃j,Complex.ofReal '' closure (A j)
  have hK : IsCompact K:=isCompact_iUnion (fun j=>(hAb j).isCompact_closure.image Complex.continuous_ofReal)
  obtain ⟨M,hM⟩:=hK.isBounded.exists_norm_le
  let R : ℝ:=max M 0+1
  refine ⟨R,by dsimp [R];positivity,?_⟩
  intro j z hz
  have hzin : z∈K := by
    apply mem_iUnion.mpr
    refine ⟨j,z.re,subset_closure hz.2,?_⟩
    simpa only [hz.1,ofReal_zero,zero_mul,add_zero] using Complex.re_add_im z
  rw [mem_ball_zero_iff]
  have hn:=hM z hzin
  dsimp [R]
  linarith [le_max_left M 0]

end Cantor.InverseSpectral.HomogeneousPW

namespace Cantor.InverseSpectral.Realization.FiniteGapData

open Set MeasureTheory Complex TauCeti InnerProductSpace Metric Bornology Filter
open Cantor.InverseSpectral.HomogeneousPW
open scoped Topology BigOperators ENNReal

variable {N : ℕ} (D : FiniteGapData N)

theorem exists_critical_perron_negative_axis_bound {kappa : ℝ} (hkappa : 0<kappa)
    (hden : ∀x∈D.finiteBands,∀r:ℝ,0<r→ENNReal.ofReal (kappa*r)≤volume (D.finiteBands∩Ioo (x-r) (x+r)))
    {G : ℝ} (hG : (∑j:Fin N,(D.right j-D.left j))≤G) :
    ∃R:ℝ,0<R ∧ (∀j,realBoundarySet (D.criticalAllocatedBoundary kappa j)⊆ball (0:ℂ) R) ∧
      ∀y:ℝ,0<y→y*(∑j:Fin N,D.exhaustedDenjoyPerron R (D.criticalAllocatedBoundary kappa j) (-(y^2:ℝ):ℂ))≤
        (4*(40/kappa)+(40/kappa+2)*G)/Real.pi := by
  obtain ⟨hprops,hoverlap⟩:=D.criticalAllocatedBoundary_properties hkappa hden
  have hAb (j:Fin N) : IsBounded (D.criticalAllocatedBoundary kappa j):=
    (isCompact_Icc : IsCompact (Icc (D.criticalRoot j-2*D.criticalRadius j) (D.criticalRoot j+2*D.criticalRadius j))).isBounded.subset
      ((hprops j).2.1.trans (fun x hx=>Ioo_subset_Icc_self hx.2))
  obtain ⟨R,hR,hAin⟩:=exists_common_perron_base (D.criticalAllocatedBoundary kappa) hAb
  refine ⟨R,hR,hAin,?_⟩
  intro y hy
  have hL : 0≤40/kappa:=by positivity
  have hmass : (∑j:Fin N,volume.real (D.criticalAllocatedBoundary kappa j))≤2*G:=
    (Cantor.MainAssembly.critical_allocation_total_mass_le D _ (fun j=>(hprops j).2.1)).trans
      (mul_le_mul_of_nonneg_left hG (by norm_num))
  have hgap : volume.real D.finiteOpenGaps≤G:=D.finiteOpenGaps_mass_le.trans hG
  have hh:=D.square_perron_sum_negative_axis_le hR (D.criticalAllocatedBoundary kappa) hAin
    (fun j=>(hprops j).1) hAb (fun j=>(hprops j).2.2.2) hL hoverlap hy
  apply hh.trans
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  nlinarith [mul_le_mul_of_nonneg_left hgap hL]

#print axioms exists_critical_perron_negative_axis_bound

end Cantor.InverseSpectral.Realization.FiniteGapData
