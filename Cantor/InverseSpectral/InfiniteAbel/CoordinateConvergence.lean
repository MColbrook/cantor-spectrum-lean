module

public import Cantor.InverseSpectral.InfiniteAbel.CoordinateUniqueness
public import Cantor.InverseSpectral.InfiniteAbel.HarmonicBoundaryCompactness
public import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-! # Constructed infinite coordinates and genuine convergence of the whole prefix family

The unique bounded Dirichlet solution is obtained from the proved
existence theorem. Every subsequence has an actual further harmonic
subsequence with the same boundary values; logarithmic-barrier uniqueness
identifies that limit. The canonical subsequence principle proves locally
uniform convergence of the whole prefix sequence on the original domain.
No DCT or infinite Abel-map injectivity is inferred from this result.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter MeasureTheory Metric Set TauCeti InnerProductSpace
open Cantor.MainAssembly Cantor.InverseSpectral.Realization
open Cantor.InverseSpectral.Realization.Boundary
open scoped Topology ENNReal

variable {E : Set ℝ} (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
  (enum : ℕ≃ComplementaryGap E) (D : ∀n,FiniteGapData n) (labels : ∀n,Fin n≃Fin n)
  (ha : ∀n (j : Fin n),(D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n),(D n).right (labels n j)=(enum j.val).right)
  {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
  (hden : ∀c∈E,∀r : ℝ,0<r →
    ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (c-r) (c+r)))

def infiniteHarmonicCoordinate (j : ℕ) : ℂ→ℝ :=
  (existsUnique_infiniteHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden j).choose

theorem infiniteHarmonicCoordinate_spec (j : ℕ) :
    Continuous (infiniteHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden j) ∧
      HarmonicOnNhd (infiniteHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden j) (realCarrier E)ᶜ ∧
      (∀z,infiniteHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden j z∈Icc (0:ℝ) 1) ∧
      (∀ξ∈realCarrier E,infiniteHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden j ξ=
        harmonicCoordinateBoundary enum j ξ) :=
  (existsUnique_infiniteHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden j).choose_spec.1

theorem tendstoLocallyUniformlyOn_prefixHarmonicCoordinate (j : ℕ) :
    TendstoLocallyUniformlyOn (prefixHarmonicCoordinate enum D labels j)
      (infiniteHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden j) atTop (realCarrier E)ᶜ := by
  classical
  let omega := infiniteHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden j
  obtain ⟨hoc,hoh,hob,hot⟩ := infiniteHarmonicCoordinate_spec hE hmin hU enum D labels ha hb hk hk1 hden j
  have hΩ : IsOpen (realCarrier E)ᶜ := (isClosed_realCarrier hE).isOpen_compl
  apply TauCeti.tendstoLocallyUniformlyOn_of_forall_exists_subseq hΩ
  intro psi hpsi
  let F : ℕ→ℂ→ℝ := fun n=>prefixHarmonicCoordinate enum D labels j (psi n)
  let b : ℂ→ℝ := harmonicCoordinateBoundary enum j
  have hlocal := locally_eventually_harmonic_comp_strictMono
    (prefixHarmonicCoordinate_local_harmonic_exhaustion enum D labels ha hb hE hmin hU j) psi hpsi
  have hboundary : ∀n,∀z∉(realCarrier E)ᶜ,F n z=b z := by
    intro n z hz
    exact prefixHarmonicCoordinate_boundary_value enum D labels ha hb hmin j (psi n)
      (by simpa only [mem_compl_iff,not_not] using hz)
  have hmod : ∀ξ∉(realCarrier E)ᶜ,∀epsilon : ℝ,0<epsilon → ∃delta : ℝ,0<delta ∧
      ∀n : ℕ,∀z : ℂ,dist z ξ≤delta → |F n z-b ξ|<epsilon := by
    intro ξ hξ epsilon hepsilon
    have hξE : ξ∈realCarrier E := by simpa only [mem_compl_iff,not_not] using hξ
    have hξreal : ξ=(ξ.re:ℂ) := Complex.ext (by simp) (by simp [hξE.1])
    obtain ⟨delta,hdelta,hδ⟩ := exists_prefixHarmonicCoordinate_boundary_modulus
      enum D labels ha hb hE hmin j hk hk1 (hden ξ.re hξE.2) hepsilon
    refine ⟨delta,hdelta,fun n z hz=>?_⟩
    exact hδ (psi n) z (by rw [←hξreal];simpa only [dist_eq_norm] using hz)
  obtain ⟨phi,hphi,v,hvc,hvh,hvb,hvt,hconv,_⟩ :=
    exists_subseq_continuous_harmonic_boundary_limit hΩ
      (fun n=>continuous_prefixHarmonicCoordinate enum D labels j (psi n))
      (fun n z=>prefixHarmonicCoordinate_mem_Icc enum D labels j (psi n) z)
      hlocal b hboundary hmod
  have hvo : v=omega := bounded_harmonic_eq_of_same_homogeneous_trace hE hmin.1 hk
    (by simpa only [mul_one,zero_sub,zero_add] using hden 0 hmin.1 1 (by norm_num))
    hvc hoc hvh hoh hvb hob (fun ξ hξ=>(hvt ξ (by simpa only [mem_compl_iff,not_not] using hξ)).trans
      (hot ξ hξ).symm)
  refine ⟨phi,hphi,?_⟩
  rwa [hvo] at hconv

theorem tendsto_prefixHarmonicCoordinate_pointwise (j : ℕ) (z : ℂ) :
    Tendsto (fun n=>prefixHarmonicCoordinate enum D labels j n z) atTop
      (𝓝 (infiniteHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden j z)) := by
  classical
  by_cases hz : z∈realCarrier E
  · have hvalue := (infiniteHarmonicCoordinate_spec hE hmin hU enum D labels ha hb hk hk1 hden j).2.2.2 z hz
    rw [hvalue]
    apply tendsto_const_nhds.congr'
    filter_upwards [] with n
    exact (prefixHarmonicCoordinate_boundary_value enum D labels ha hb hmin j n hz).symm
  · exact (tendstoLocallyUniformlyOn_prefixHarmonicCoordinate hE hmin hU enum D labels ha hb hk hk1 hden j).tendsto_at hz

#print axioms infiniteHarmonicCoordinate
#print axioms infiniteHarmonicCoordinate_spec
#print axioms tendstoLocallyUniformlyOn_prefixHarmonicCoordinate
#print axioms tendsto_prefixHarmonicCoordinate_pointwise

end Cantor.InverseSpectral.InfiniteAbel
