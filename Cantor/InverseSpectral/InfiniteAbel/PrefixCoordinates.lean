module

public import Cantor.InverseSpectral.InfiniteAbel.HarmonicCompactness
public import Cantor.InverseSpectral.InfiniteAbel.UniformCoordinateBoundary
public import Cantor.InverseSpectral.Realization.Boundary.SpectralExhaustion

/-! # Actual finite-prefix harmonic coordinates for the original spectrum

The selected original gap is retained from the first stage onward.
Ordinary finite gap labels identify its physical endpoints exactly.
The original Denjoy domain is exhausted by the literal finite-prefix
domains; bounded harmonic compactness therefore constructs an actual
interior limit, and homogeneity gives its common boundary modulus.

Attribution: the actual gap/domain exhaustion reuses the separate
`Boundary.SpectralExhaustion` proof and its complementary-gap geometry.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

def prefixHarmonicCoordinate {E : Set ℝ} (_enum : ℕ≃ComplementaryGap E)
    (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n) (j n : ℕ) : ℂ→ℝ :=
  (D (n+j+1)).normalizedHarmonicCoordinate (labels (n+j+1) ⟨j,by omega⟩)

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
  (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
  (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)

theorem continuous_prefixHarmonicCoordinate (j n : ℕ) :
    Continuous (prefixHarmonicCoordinate enum D labels j n) :=
  (D (n+j+1)).continuous_normalizedHarmonicCoordinate _

theorem prefixHarmonicCoordinate_mem_Icc (j n : ℕ) (z : ℂ) :
    prefixHarmonicCoordinate enum D labels j n z∈Icc (0:ℝ) 1 :=
  (D (n+j+1)).normalizedHarmonicCoordinate_mem_Icc _ z

include ha hb in
theorem prefixHarmonicCoordinate_boundary_value (hmin : IsLeast E 0) (j n : ℕ)
    {z : ℂ} (hz : z∈realCarrier E) :
    prefixHarmonicCoordinate enum D labels j n z=
      if (enum j).right≤z.re then (1:ℝ) else 0 := by
  have hsub := labeled_prefix_bands_contains_original hmin enum D labels ha hb (n+j+1)
  change (D (n+j+1)).normalizedHarmonicCoordinate (labels (n+j+1) ⟨j,by omega⟩) z=_
  rw [(D (n+j+1)).normalizedHarmonicCoordinate_spectral_value _ ⟨hz.1,hsub hz.2⟩]
  have hright : (D (n+j+1)).right (labels (n+j+1) ⟨j,by omega⟩)=(enum j).right := hb _ _
  rw [hright]

include ha hb in
theorem exists_labeled_prefix_domain_neighborhood (hE : IsClosed E) (hmin : IsLeast E 0)
    (hU : ¬BddAbove E) {z : ℂ} (hz : z∈(realCarrier E)ᶜ) :
    ∃r>0,ball z (2*r)⊆(realCarrier E)ᶜ ∧ ∃n0 : ℕ,∀n : ℕ,n0≤n →
      ball z (2*r)⊆(realCarrier (D n).finiteBands)ᶜ := by
  have hsome : ∃n0 : ℕ,z∈(realCarrier (D n0).finiteBands)ᶜ := by
    by_cases hzim : z.im=0
    · have hnotE : z.re∉E := fun hx=>hz ⟨hzim,hx⟩
      by_cases hx0 : 0≤z.re
      · obtain ⟨g,hg⟩ := ComplementaryGap.exists_gap_of_not_mem hE hmin.1 hU hx0 hnotE
        let l : ℕ := enum.symm g
        refine ⟨l+1,fun hzin=>?_⟩
        have hprefix := (mem_labeled_prefix_finiteBands_iff enum D labels ha hb (l+1) z.re).mp hzin.2
        apply hprefix.2 l (Nat.lt_succ_self l)
        simpa only [l,Equiv.apply_symm_apply] using hg
      · exact ⟨0,fun hzin=>hx0 hzin.2.1⟩
    · exact ⟨0,fun hzin=>hzim hzin.1⟩
  obtain ⟨n0,hz0⟩ := hsome
  have hopen : IsOpen (realCarrier (D n0).finiteBands)ᶜ :=
    (isClosed_realCarrier (D n0).isClosed_finiteBands).isOpen_compl
  obtain ⟨rho,hrho,hball⟩ := Metric.isOpen_iff.mp hopen z hz0
  have hscale : 2*(rho/2)=rho := by ring
  refine ⟨rho/2,by positivity,?_,n0,fun n hn=>?_⟩
  · rw [hscale]
    intro w hw hwin
    exact hball hw ⟨hwin.1,labeled_prefix_bands_contains_original hmin enum D labels ha hb n0 hwin.2⟩
  · rw [hscale]
    intro w hw hwin
    exact hball hw ⟨hwin.1,(antitone_labeled_prefix_finiteBands enum D labels ha hb hn) hwin.2⟩

include ha hb in
theorem prefixHarmonicCoordinate_local_harmonic_exhaustion
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E) (j : ℕ) :
    ∀z∈(realCarrier E)ᶜ,∃r>0,ball z (2*r)⊆(realCarrier E)ᶜ ∧
      ∃n0 : ℕ,∀n,HarmonicOnNhd (prefixHarmonicCoordinate enum D labels j (n+n0)) (ball z (2*r)) := by
  intro z hz
  obtain ⟨r,hr,hsub,n0,harm⟩ := exists_labeled_prefix_domain_neighborhood enum D labels ha hb hE hmin hU hz
  refine ⟨r,hr,hsub,n0,fun n=>?_⟩
  exact ((D ((n+n0)+j+1)).harmonicOnNhd_normalizedHarmonicCoordinate _).mono
    (harm _ (by omega))

include ha hb in
theorem exists_prefixHarmonicCoordinate_harmonic_subseq
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E) (j : ℕ) :
    ∃phi : ℕ→ℕ,StrictMono phi ∧ ∃v : ℂ→ℝ,ContinuousOn v (realCarrier E)ᶜ ∧
      HarmonicOnNhd v (realCarrier E)ᶜ ∧
      TendstoLocallyUniformlyOn (fun n=>prefixHarmonicCoordinate enum D labels j (phi n))
        v atTop (realCarrier E)ᶜ := by
  apply exists_subseq_harmonic_of_locally_eventually_harmonic (isClosed_realCarrier hE).isOpen_compl
    (fun n=>(continuous_prefixHarmonicCoordinate enum D labels j n).continuousOn)
    (M:=1) ?_ (prefixHarmonicCoordinate_local_harmonic_exhaustion enum D labels ha hb hE hmin hU j)
  intro n z _
  simpa only [Real.norm_eq_abs,prefixHarmonicCoordinate] using
    (D (n+j+1)).abs_normalizedHarmonicCoordinate_le_one _ z

include ha hb in
theorem exists_prefixHarmonicCoordinate_boundary_modulus (hE : IsClosed E) (hmin : IsLeast E 0)
    (j : ℕ) {c kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀r : ℝ,0<r → ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (c-r) (c+r)))
    {epsilon : ℝ} (hepsilon : 0<epsilon) :
    ∃delta : ℝ,0<delta ∧ ∀n : ℕ,∀z : ℂ,‖z-(c:ℂ)‖≤delta →
      |prefixHarmonicCoordinate enum D labels j n z-(if (enum j).right≤c then (1:ℝ) else 0)|<epsilon := by
  simpa only [prefixHarmonicCoordinate] using exists_uniform_normalizedCoordinate_boundary_modulus hE
    (a:=(enum j).left) (b:=(enum j).right)
    (fun n=>D (n+j+1)) (fun n=>labels (n+j+1) ⟨j,by omega⟩)
    (fun n=>ha (n+j+1) ⟨j,by omega⟩) (fun n=>hb (n+j+1) ⟨j,by omega⟩)
    (fun n=>labeled_prefix_bands_contains_original hmin enum D labels ha hb (n+j+1)) hk hk1 hden hepsilon

#print axioms continuous_prefixHarmonicCoordinate
#print axioms prefixHarmonicCoordinate_mem_Icc
#print axioms prefixHarmonicCoordinate_boundary_value
#print axioms exists_labeled_prefix_domain_neighborhood
#print axioms prefixHarmonicCoordinate_local_harmonic_exhaustion
#print axioms exists_prefixHarmonicCoordinate_harmonic_subseq
#print axioms exists_prefixHarmonicCoordinate_boundary_modulus

end Cantor.InverseSpectral.InfiniteAbel
