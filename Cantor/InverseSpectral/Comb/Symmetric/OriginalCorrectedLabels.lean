module

public import Cantor.InverseSpectral.Comb.Symmetric.OriginalCorrectedConstruction
public import Cantor.InverseSpectral.Comb.Symmetric.LabeledEndpointTails
public import Cantor.InverseSpectral.InfiniteAbel.ExtendedFiniteCoordinates

/-! # The corrected endpoint limits use the literal retained original labels

The explicit index identity is retained from the actual side construction.
It identifies the extended finite endpoints used by the harmonic-coordinate
and Abel-map proofs, including their literal out-of-range definitions.
No permutation or endpoint-label compatibility is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.OriginalCorrectedData

open Set Complex Filter Metric Function TauCeti UpperHalfPlane MeasureTheory
open Cantor.MainAssembly Cantor.InverseSpectral.Realization Cantor.InverseSpectral.Realization.Boundary
open Cantor.InverseSpectral.InfiniteAbel
open scoped Topology BigOperators

variable {E : Set ℝ} (d : OriginalCorrectedData E)

theorem labeled_endpoint_tails (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E) :
    ∀j : ℕ,∃n0 : ℕ,∃i : ∀n,Fin (d.corrected_subsequence (n+n0)),
      (∀n,((d.labels (d.corrected_subsequence (n+n0))).symm (i n)).val=j) ∧
      Tendsto (fun n => (d.corrected (d.corrected_subsequence (n+n0))).left (i n)) atTop
        (𝓝 (d.enumeration j).left) ∧
      Tendsto (fun n => (d.corrected (d.corrected_subsequence (n+n0))).right (i n)) atTop
        (𝓝 (d.enumeration j).right) := by
  have hrealIm (x : ℝ) : (d.spectralMap (x:ℂ)).im=infiniteMartin d.original (x:ℂ) := by
    rw [d.spectralMap_eq]
    exact actual_spectralLimitExtension_real_im d.enumeration d.original d.labels d.original_left
      d.original_right d.original_budget hE hmin hU d.densityConstant_pos d.densityConstant_le_one
      d.density d.original_subsequence_strictMono d.theta_holomorphic d.theta_convergence x
  have hp : ∀j,d.comb.position j=infiniteSlitBase d.theta d.critical j := by
    intro j
    simpa only [infiniteSlitBase,d.spectralMap_eq] using d.position j
  have hh : ∀j,d.comb.height j=infiniteSlitHeight d.original d.critical j :=
    fun j => (d.height j).trans (hrealIm (d.critical j))
  have hm : MapsTo (spectralLimitExtension d.theta) upperHalfPlaneSet d.comb.domain := by
    rw [←d.spectralMap_eq]
    exact d.spectralMap_bijective.mapsTo
  obtain ⟨hlval,hrval,hlheight,hrheight,hlside,hrside⟩ :=
    original_slit_access_of_actual_prefixes d.enumeration d.original d.labels d.original_left
      d.original_right d.original_budget hE hmin hU d.densityConstant_pos d.densityConstant_le_one
      d.density d.original_subsequence_strictMono d.theta_holomorphic d.theta_convergence
      d.critical_in_gap d.critical_convergence d.theta_injective d.comb hm hp hh
  rw [←d.spectralMap_eq] at hlval hrval hlheight hrheight hlside hrside
  exact corrected_prefix_actual_labeled_endpoint_tails d.comb d.labels d.corrected d.critical_in_gap
    d.corrected_position d.corrected_height d.corrected_budget d.corrected_subsequence_strictMono
    d.corrected_map_convergence d.spectralMap_continuous d.spectralMap_holomorphic
    d.spectralMap_bijective d.spectralMap_real_order hlval hrval hlheight hrheight hlside hrside

theorem tendsto_extended_finite_endpoints (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (j : ℕ) :
    Tendsto (fun n => extendedFiniteLeft (fun n => d.corrected (d.corrected_subsequence n))
      (fun n => d.labels (d.corrected_subsequence n)) n j) atTop (𝓝 (d.enumeration j).left) ∧
    Tendsto (fun n => extendedFiniteRight (fun n => d.corrected (d.corrected_subsequence n))
      (fun n => d.labels (d.corrected_subsequence n)) n j) atTop (𝓝 (d.enumeration j).right) := by
  obtain ⟨n0,i,hlabel,hl,hr⟩ := d.labeled_endpoint_tails hE hmin hU j
  have hj (n : ℕ) : j<d.corrected_subsequence (n+n0) := by
    rw [←hlabel n]
    exact ((d.labels (d.corrected_subsequence (n+n0))).symm (i n)).isLt
  have hi (n : ℕ) : d.labels (d.corrected_subsequence (n+n0)) ⟨j,hj n⟩=i n := by
    have he : (d.labels (d.corrected_subsequence (n+n0))).symm (i n)=⟨j,hj n⟩ := Fin.ext (hlabel n)
    rw [←he]
    exact (d.labels (d.corrected_subsequence (n+n0))).apply_symm_apply (i n)
  constructor
  · apply tendsto_real_of_nat_add_tail n0
    apply hl.congr'
    filter_upwards with n
    simp only [extendedFiniteLeft,dif_pos (hj n),hi]
  · apply tendsto_real_of_nat_add_tail n0
    apply hr.congr'
    filter_upwards with n
    simp only [extendedFiniteRight,dif_pos (hj n),hi]

theorem tendsto_shifted_extended_finite_endpoints
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E) (j : ℕ) :
    Tendsto (fun n => extendedFiniteLeft (fun n => d.corrected (d.corrected_subsequence (n+1)))
      (fun n => d.labels (d.corrected_subsequence (n+1))) n j) atTop (𝓝 (d.enumeration j).left) ∧
    Tendsto (fun n => extendedFiniteRight (fun n => d.corrected (d.corrected_subsequence (n+1)))
      (fun n => d.labels (d.corrected_subsequence (n+1))) n j) atTop (𝓝 (d.enumeration j).right) := by
  have hshift : StrictMono (fun n : ℕ => n+1) := fun i j hij => Nat.add_lt_add_right hij 1
  have h := d.tendsto_extended_finite_endpoints hE hmin hU j
  exact ⟨h.1.comp hshift.tendsto_atTop,h.2.comp hshift.tendsto_atTop⟩

#print axioms labeled_endpoint_tails
#print axioms tendsto_extended_finite_endpoints
#print axioms tendsto_shifted_extended_finite_endpoints

end Cantor.InverseSpectral.Comb.OriginalCorrectedData
