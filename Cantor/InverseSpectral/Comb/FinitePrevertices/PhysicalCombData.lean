module

public import Cantor.InverseSpectral.Comb.FinitePrevertices.MartinIdentification
public import Cantor.InverseSpectral.Comb.FinitePrevertices.SlitImages

/-! # Exact realization of arbitrary ordered finite comb data

The extracted physical finite gaps recover every given slit position
and height with the same index. The existence theorem constructs the
normalized map and the endpoints internally; neither physical endpoints
nor a conformal or spectral correspondence is an input.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.SlitPrevertices

open Set Complex Metric Bornology Filter Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization
open scoped Topology

variable {N : ℕ} {D : Comb.Data (Fin N)} {F : ℂ → ℂ} (P : SlitPrevertices D F)
  (hposition : StrictMono D.position)
  (hFc : ContinuousOn F {z | 0 ≤ z.im})
  (hFd : DifferentiableOn ℂ F upperHalfPlaneSet)
  (hFU : BijOn F upperHalfPlaneSet D.domain) (hF0 : F 0 = 0)
  (hFinf : Tendsto F (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cobounded ℂ))
  (hFas : Tendsto (fun z => F z/z^((1/2:ℝ):ℂ))
    (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 1))

local notation "G" => P.toFiniteGapData hposition (D.monotone_re_real_boundary hFc hFd hFU hFas)

include hF0 hFinf

theorem physical_slit_coordinates_eq (j : Fin N) :
    (G).finiteSlitBase j = D.position j ∧ (G).finiteSlitHeight j = D.height j := by
  have hEq := P.eqOn_actual_finiteQuasimomentum hposition hFc hFd hFU hF0 hFinf hFas
  have hboundary (x : ℝ) : (G).finiteQuasimomentumBoundary x = F (x:ℂ) := by
    rw [← (G).finiteQuasimomentumExtension_ofReal]
    exact (hEq (by simp)).symm
  have hleft := (G).finiteBoundary_mem_slit j
    (x := P.left j) (show P.left j ∈ Icc ((G).left j) ((G).right j) from ⟨le_rfl,(P.width_pos j).le⟩)
  rw [hboundary] at hleft
  have hbase : (G).finiteSlitBase j = D.position j :=
    hleft.1.symm.trans ((P.fiber j _).mpr ⟨le_rfl,(P.width_pos j).le⟩)
  have himage :
      {z : ℂ | z.re = (G).finiteSlitBase j ∧ 0 ≤ z.im ∧ z.im ≤ (G).finiteSlitHeight j} =
      {z : ℂ | z.re = D.position j ∧ 0 ≤ z.im ∧ z.im ≤ D.height j} := by
    calc
      _ = (G).finiteQuasimomentumBoundary '' Icc ((G).left j) ((G).right j) :=
        ((G).finiteBoundary_gap_image j).symm
      _ = (fun x : ℝ => F (x:ℂ)) '' Icc (P.left j) (P.right j) := by
        rw [show (G).finiteQuasimomentumBoundary = fun x : ℝ => F (x:ℂ) from funext hboundary]
        rfl
      _ = _ := P.closed_slit_image hFc hFd hFU hFinf j
  have hGtop : (⟨(G).finiteSlitBase j,(G).finiteSlitHeight j⟩:ℂ) ∈
      {z : ℂ | z.re = (G).finiteSlitBase j ∧ 0 ≤ z.im ∧ z.im ≤ (G).finiteSlitHeight j} :=
    ⟨rfl,((G).finiteSlitHeight_pos j).le,le_rfl⟩
  have hDtop : (⟨D.position j,D.height j⟩:ℂ) ∈
      {z : ℂ | z.re = D.position j ∧ 0 ≤ z.im ∧ z.im ≤ D.height j} :=
    ⟨rfl,D.height_nonneg j,le_rfl⟩
  rw [himage] at hGtop
  rw [← himage] at hDtop
  exact ⟨hbase,le_antisymm hGtop.2.2 hDtop.2.2⟩

#print axioms physical_slit_coordinates_eq

end Cantor.InverseSpectral.Comb.SlitPrevertices

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Filter Bornology TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization
open scoped Topology

theorem exists_actual_finite_gap_data {N : ℕ} (D : Comb.Data (Fin N))
    (hposition : StrictMono D.position) (hheight : ∀ j, 0 < D.height j) :
    ∃ G : FiniteGapData N, (∀ j, G.finiteSlitBase j = D.position j) ∧
      (∀ j, G.finiteSlitHeight j = D.height j) ∧
      BijOn G.finiteQuasimomentumExtension upperHalfPlaneSet D.domain := by
  obtain ⟨F,hFc,hFd,hFU,hF0,hFinf,hFas⟩ := D.exists_finite_normalized_map
  obtain ⟨P⟩ := D.exists_slit_prevertices hFc hFd hFU hF0 hFinf hFas hheight
  let G := P.toFiniteGapData hposition (D.monotone_re_real_boundary hFc hFd hFU hFas)
  have hcoords := P.physical_slit_coordinates_eq hposition hFc hFd hFU hF0 hFinf hFas
  have hEq := P.eqOn_actual_finiteQuasimomentum hposition hFc hFd hFU hF0 hFinf hFas
  refine ⟨G,fun j => (hcoords j).1,fun j => (hcoords j).2,?_⟩
  exact hFU.congr (hEq.mono (fun z hz => (show 0 < z.im from hz).le))

#print axioms exists_actual_finite_gap_data

end Cantor.InverseSpectral.Comb.Data
