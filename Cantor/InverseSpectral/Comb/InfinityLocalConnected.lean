module

public import Cantor.InverseSpectral.Comb.InfinityConnected

/-! # Local connectivity of the genuine one-point compactified comb boundary

The connected tail neighborhoods are cofinal among all infinity
neighborhoods because every compact boundary subset has bounded planar
coordinates. Finite points use the original proved local path connectivity.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Metric Bornology Filter
open scoped Topology BigOperators OnePoint

variable {J : Type*} [Countable J] (D : Comb.Data J)

theorem exists_compactifiedTail_subset {U : Set (OnePoint D.boundary)}
    (hU : U∈𝓝 (∞ : OnePoint D.boundary)) :
    ∃R : ℝ,(∑'j,D.height j)<R ∧ D.compactifiedTail R⊆U := by
  obtain ⟨K,⟨hKcl,hK⟩,hKU⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hU
  obtain ⟨r,hr⟩ := (hK.image continuous_subtypeVal).isBounded.subset_ball (0:ℂ)
  let R := max r ((∑'j,D.height j)+1)
  have hRM : (∑'j,D.height j)<R := by dsimp [R];linarith [le_max_right r ((∑'j,D.height j)+1)]
  refine ⟨R,hRM,?_⟩
  intro z hz
  rcases mem_insert_iff.mp hz with hInf | hz
  · subst z
    exact hKU (Or.inr rfl)
  · obtain ⟨w,hw,rfl⟩ := hz
    apply hKU
    apply Or.inl
    refine ⟨w,?_,rfl⟩
    intro hwK
    have hball := hr ⟨w,hwK,rfl⟩
    have hnorm : ‖w.val‖<r := by simpa only [mem_ball,dist_zero_right] using hball
    have hrR : r≤R := le_max_left _ _
    change R<w.val.re ∨ R<w.val.im at hw
    rcases hw with hre | him
    · linarith [Complex.re_le_norm w.val]
    · linarith [Complex.im_le_norm w.val]

theorem locallyConnected_onePoint_boundary : LocallyConnectedSpace (OnePoint D.boundary) := by
  letI : LocallyPathConnectedSpace D.boundary := D.locallyPathConnected_boundary
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro z U hU
  induction z using OnePoint.rec with
  | infty =>
      obtain ⟨R,hR,hsub⟩ := D.exists_compactifiedTail_subset hU
      refine ⟨D.compactifiedTail R,
        (D.isOpen_compactifiedTail (D.total_height_nonneg.trans hR.le)).mem_nhds (mem_insert _ _),
        D.isPreconnected_compactifiedTail hR,hsub⟩
  | coe x =>
      have hpre : ((↑) : D.boundary→OnePoint D.boundary) ⁻¹' U∈𝓝 x :=
        OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hU
      obtain ⟨V,hV,hconn,hVU⟩ :=
        (locallyConnectedSpace_iff_connected_subsets.mp (inferInstance : LocallyConnectedSpace D.boundary)) x _ hpre
      refine ⟨((↑) : D.boundary→OnePoint D.boundary) '' V,?_,
        hconn.image _ OnePoint.continuous_coe.continuousOn,?_⟩
      · rw [OnePoint.nhds_coe_eq]
        exact Filter.image_mem_map hV
      · rintro w ⟨y,hy,rfl⟩
        exact hVU hy

#print axioms exists_compactifiedTail_subset
#print axioms locallyConnected_onePoint_boundary

end Cantor.InverseSpectral.Comb.Data
