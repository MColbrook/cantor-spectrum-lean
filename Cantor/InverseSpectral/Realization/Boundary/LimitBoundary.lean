module

public import Cantor.InverseSpectral.Realization.Boundary.UniformBoundaryDecay

/-! # The actual infinite spectral-map imaginary part vanishes at E

The common modulus of the actual finite Martin functions passes to their
genuine locally uniform spectral-map limit. The resulting limit at every
original homogeneous spectral point is proved, rather than supplied as a
Dirichlet or regularity assumption.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane TauCeti InnerProductSpace MeasureTheory Metric
open scoped Topology BigOperators

theorem tendsto_im_spectralMap_zero_at_original_boundary {E : Set ℝ} (hE : IsClosed E)
    {k : ℕ→ℕ} (D : ∀n, FiniteGapData (k n)) {G c kappa : ℝ}
    (hG : ∀n, (∑j : Fin (k n), ((D n).right j-(D n).left j))≤G)
    (hsub : ∀n, E⊆(D n).finiteBands) (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (c-r) (c+r)))
    {Theta : ℂ→ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentum) Theta atTop upperHalfPlaneSet) :
    Tendsto (fun z => (Theta z).im) (𝓝[upperHalfPlaneSet] (c:ℂ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro epsilon hepsilon
  obtain ⟨delta,hdelta,hsmall⟩ := exists_uniform_finiteMartin_boundary_modulus hE D hG hsub hk hk1
    hden (half_pos hepsilon)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (c:ℂ) hdelta)]
    with z hz hznear
  have hlim := (hconv.tendsto_at hz).im
  have hzero : 0≤(Theta z).im := ge_of_tendsto hlim (Eventually.of_forall (fun n => by
    have hnonneg := (D n).finiteMartin_nonneg z
    rwa [(D n).finiteMartin_eq_im hz.le,(D n).finiteQuasimomentumExtension_eq hz] at hnonneg))
  have hbound : (Theta z).im≤epsilon/2 := le_of_tendsto hlim (Eventually.of_forall (fun n => by
    have hdist : ‖z-(c:ℂ)‖<delta := by simpa only [mem_ball,dist_eq_norm] using hznear
    have hb := (hsmall n z hdist.le).le
    rwa [(D n).finiteMartin_eq_im hz.le,(D n).finiteQuasimomentumExtension_eq hz] at hb))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hzero]
  linarith

#print axioms tendsto_im_spectralMap_zero_at_original_boundary

end Cantor.InverseSpectral.Realization.Boundary
