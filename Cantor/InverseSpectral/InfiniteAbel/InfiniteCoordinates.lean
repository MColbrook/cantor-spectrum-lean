module

public import Cantor.InverseSpectral.InfiniteAbel.PrefixCoordinates
public import Cantor.InverseSpectral.InfiniteAbel.BoundaryLimitExtension

/-! # Constructed actual harmonic coordinates for the infinite original spectrum

The actual finite-prefix coordinates have an interior harmonic
subsequential limit. Their proved common homogeneous boundary modulus
extends it continuously to the entire plane with the literal spectral
step values. Positivity and the bound one pass by actual pointwise
convergence. No infinite Dirichlet solution is supplied as a hypothesis.
Uniqueness and convergence of the whole sequence are subsequent steps.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

def harmonicCoordinateBoundary {E : Set ℝ} (enum : ℕ≃ComplementaryGap E) (j : ℕ) (z : ℂ) : ℝ :=
  if (enum j).right≤z.re then 1 else 0

theorem exists_infiniteHarmonicCoordinate_subseq {E : Set ℝ}
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    (enum : ℕ≃ComplementaryGap E) (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
    (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
    (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
    {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀c∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (c-r) (c+r))) (j : ℕ) :
    ∃phi : ℕ→ℕ,StrictMono phi ∧ ∃omega : ℂ→ℝ,Continuous omega ∧
      HarmonicOnNhd omega (realCarrier E)ᶜ ∧ (∀z,omega z∈Icc (0:ℝ) 1) ∧
      (∀ξ∈realCarrier E,omega ξ=harmonicCoordinateBoundary enum j ξ) ∧
      TendstoLocallyUniformlyOn (fun n=>prefixHarmonicCoordinate enum D labels j (phi n))
        omega atTop (realCarrier E)ᶜ ∧
      ∀z,Tendsto (fun n=>prefixHarmonicCoordinate enum D labels j (phi n) z) atTop (𝓝 (omega z)) := by
  classical
  obtain ⟨phi,hphi,v,hv,hharm,hconv⟩ :=
    exists_prefixHarmonicCoordinate_harmonic_subseq enum D labels ha hb hE hmin hU j
  let F : ℕ→ℂ→ℝ := fun n=>prefixHarmonicCoordinate enum D labels j (phi n)
  let b : ℂ→ℝ := harmonicCoordinateBoundary enum j
  have hboundary : ∀n,∀z∉(realCarrier E)ᶜ,F n z=b z := by
    intro n z hz
    have hzE : z∈realCarrier E := by simpa only [mem_compl_iff,not_not] using hz
    have hsub := labeled_prefix_bands_contains_original hmin enum D labels ha hb (phi n+j+1)
    change (D (phi n+j+1)).normalizedHarmonicCoordinate
      (labels (phi n+j+1) ⟨j,by omega⟩) z=b z
    rw [(D (phi n+j+1)).normalizedHarmonicCoordinate_spectral_value _ ⟨hzE.1,hsub hzE.2⟩]
    have hright : (D (phi n+j+1)).right (labels (phi n+j+1) ⟨j,by omega⟩)=(enum j).right := hb _ _
    rw [hright]
    rfl
  have hmod : ∀ξ∉(realCarrier E)ᶜ,∀epsilon : ℝ,0<epsilon → ∃delta : ℝ,0<delta ∧
      ∀n : ℕ,∀z : ℂ,dist z ξ≤delta → |F n z-b ξ|<epsilon := by
    intro ξ hξ epsilon hepsilon
    have hξE : ξ∈realCarrier E := by simpa only [mem_compl_iff,not_not] using hξ
    have hξreal : ξ=(ξ.re:ℂ) := Complex.ext (by simp) (by simp [hξE.1])
    obtain ⟨delta,hdelta,hδ⟩ := exists_prefixHarmonicCoordinate_boundary_modulus
      enum D labels ha hb hE hmin j hk hk1 (hden ξ.re hξE.2) hepsilon
    refine ⟨delta,hdelta,fun n z hz=>?_⟩
    exact hδ (phi n) z (by rw [←hξreal];simpa only [dist_eq_norm] using hz)
  let omega : ℂ→ℝ := boundaryLimitExtension (realCarrier E)ᶜ b v
  have hpoint : ∀z,Tendsto (fun n=>F n z) atTop (𝓝 (omega z)) :=
    tendsto_boundaryLimitExtension_pointwise hconv hboundary
  refine ⟨phi,hphi,omega,continuous_boundaryLimitExtension
    (isClosed_realCarrier hE).isOpen_compl hv hconv hboundary hmod,
    harmonicOnNhd_boundaryLimitExtension (isClosed_realCarrier hE).isOpen_compl hharm,?_,?_,?_,hpoint⟩
  · intro z
    exact isClosed_Icc.mem_of_tendsto (hpoint z) (Eventually.of_forall
      (fun n=>prefixHarmonicCoordinate_mem_Icc enum D labels j (phi n) z))
  · intro ξ hξ
    exact boundaryLimitExtension_eq_boundary (by simpa only [mem_compl_iff,not_not] using hξ)
  · apply hconv.congr_right
    intro z hz
    simp only [omega,boundaryLimitExtension,ite_eq_left hz]

#print axioms exists_infiniteHarmonicCoordinate_subseq

end Cantor.InverseSpectral.InfiniteAbel
