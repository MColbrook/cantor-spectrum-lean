module

public import Cantor.InverseSpectral.InfiniteAbel.BoundaryLimitExtension

/-! # Constructed harmonic compactness with actual global boundary data

Both subsequence extraction and continuous boundary extension are proved
from ordinary finite-function estimates. The statement exposes the local
eventual harmonicity, finite bounds and common modulus which applications
must discharge, and introduces no infinite harmonic function as an input.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter Metric Set TauCeti InnerProductSpace
open scoped Topology

theorem locally_eventually_harmonic_comp_strictMono {F : ℕ→ℂ→ℝ} {Ω : Set ℂ}
    (hlocal : ∀x∈Ω,∃r>0,ball x (2*r)⊆Ω ∧
      ∃n0 : ℕ,∀n,HarmonicOnNhd (F (n+n0)) (ball x (2*r)))
    (psi : ℕ→ℕ) (hpsi : StrictMono psi) :
    ∀x∈Ω,∃r>0,ball x (2*r)⊆Ω ∧
      ∃n0 : ℕ,∀n,HarmonicOnNhd (F (psi (n+n0))) (ball x (2*r)) := by
  intro x hx
  obtain ⟨r,hr,hsub,n0,harm⟩ := hlocal x hx
  have hlarge : ∀ᶠn in atTop,n0≤psi n := hpsi.tendsto_atTop.eventually (eventually_ge_atTop n0)
  obtain ⟨m,hm⟩ := eventually_atTop.mp hlarge
  refine ⟨r,hr,hsub,m,fun n=>?_⟩
  have hindex := hm (n+m) (Nat.le_add_left m n)
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le' hindex
  rw [hl]
  exact harm l

theorem exists_subseq_continuous_harmonic_boundary_limit {F : ℕ→ℂ→ℝ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hc : ∀n,Continuous (F n)) (hbound : ∀n,∀z,F n z∈Icc (0:ℝ) 1)
    (hlocal : ∀x∈Ω,∃r>0,ball x (2*r)⊆Ω ∧
      ∃n0 : ℕ,∀n,HarmonicOnNhd (F (n+n0)) (ball x (2*r)))
    (b : ℂ→ℝ) (hb : ∀n,∀z∉Ω,F n z=b z)
    (hmod : ∀x∉Ω,∀epsilon : ℝ,0<epsilon → ∃delta : ℝ,0<delta ∧
      ∀n : ℕ,∀z : ℂ,dist z x≤delta → |F n z-b x|<epsilon) :
    ∃phi : ℕ→ℕ,StrictMono phi ∧ ∃omega : ℂ→ℝ,Continuous omega ∧ HarmonicOnNhd omega Ω ∧
      (∀z,omega z∈Icc (0:ℝ) 1) ∧ (∀z∉Ω,omega z=b z) ∧
      TendstoLocallyUniformlyOn (fun n=>F (phi n)) omega atTop Ω ∧
      ∀z,Tendsto (fun n=>F (phi n) z) atTop (𝓝 (omega z)) := by
  classical
  obtain ⟨phi,hphi,v,hv,hharm,hconv⟩ := exists_subseq_harmonic_of_locally_eventually_harmonic
    hΩ (fun n=>(hc n).continuousOn) (M:=1) (fun n z _=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (hbound n z).1]
      exact (hbound n z).2) hlocal
  have hb' : ∀n,∀z∉Ω,F (phi n) z=b z := fun n z hz=>hb (phi n) z hz
  have hmod' : ∀x∉Ω,∀epsilon : ℝ,0<epsilon → ∃delta : ℝ,0<delta ∧
      ∀n : ℕ,∀z : ℂ,dist z x≤delta → |F (phi n) z-b x|<epsilon := by
    intro x hx epsilon hepsilon
    obtain ⟨delta,hdelta,hδ⟩ := hmod x hx epsilon hepsilon
    exact ⟨delta,hdelta,fun n z hz=>hδ (phi n) z hz⟩
  let omega := boundaryLimitExtension Ω b v
  have hpoint : ∀z,Tendsto (fun n=>F (phi n) z) atTop (𝓝 (omega z)) :=
    tendsto_boundaryLimitExtension_pointwise hconv hb'
  refine ⟨phi,hphi,omega,continuous_boundaryLimitExtension hΩ hv hconv hb' hmod',
    harmonicOnNhd_boundaryLimitExtension hΩ hharm,?_,?_,?_,hpoint⟩
  · intro z
    exact isClosed_Icc.mem_of_tendsto (hpoint z) (Eventually.of_forall (fun n=>hbound (phi n) z))
  · intro z hz
    exact boundaryLimitExtension_eq_boundary hz
  · apply hconv.congr_right
    intro z hz
    simp only [omega,boundaryLimitExtension,ite_eq_left hz]

#print axioms locally_eventually_harmonic_comp_strictMono
#print axioms exists_subseq_continuous_harmonic_boundary_limit

end Cantor.InverseSpectral.InfiniteAbel
