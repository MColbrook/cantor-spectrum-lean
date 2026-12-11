module

public import Cantor.InverseSpectral.Realization.Boundary.InfiniteMartin
public import Mathlib.Topology.UniformSpace.Dini

/-! # Actual all-plane Martin convergence and spectral-map identification

The continuous monotone limit satisfies canonical Dini convergence on the
entire plane, including real spectral boundaries and gaps. Pointwise
uniqueness then identifies it with the actual imaginary part of every
locally uniform finite spectral-map subsequence on the upper half-plane.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Realization.Boundary

open Complex Filter Set UpperHalfPlane MeasureTheory Cantor.MainAssembly
open scoped Topology BigOperators

variable {E : Set ℝ} (enum : ℕ≃ComplementaryGap E)
  (D : ∀n, FiniteGapData n) (labels : ∀n, Fin n≃Fin n)
  (ha : ∀n (j : Fin n), (D n).left (labels n j)=(enum j.val).left)
  (hb : ∀n (j : Fin n), (D n).right (labels n j)=(enum j.val).right)
  {G : ℝ} (hG : ∀n, (∑j : Fin n, ((D n).right j-(D n).left j))≤G)

include ha hb hG

theorem tendstoLocallyUniformly_finiteMartin_infiniteMartin
    (hE : IsClosed E) (hmin : IsLeast E 0) (hU : ¬BddAbove E)
    {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀x∈E, ∀r : ℝ, 0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r))) :
    TendstoLocallyUniformly (fun n => (D n).finiteMartin) (infiniteMartin D) atTop :=
  Monotone.tendstoLocallyUniformly_of_forall_tendsto (fun n => (D n).continuous_finiteMartin)
    (fun n m hnm z => monotone_labeled_prefix_finiteMartin enum D labels ha hb z hnm)
    (continuous_infiniteMartin enum D labels ha hb hG hE hmin hU hk hk1 hden)
    (fun z => tendsto_finiteMartin_infiniteMartin enum D labels ha hb hG z)

theorem infiniteMartin_eq_im_spectral_limit {s : ℕ→ℕ} (hs : StrictMono s) {Theta : ℂ→ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun n => (D (s n)).finiteQuasimomentum) Theta atTop upperHalfPlaneSet)
    {z : ℂ} (hz : 0<z.im) : infiniteMartin D z=(Theta z).im := by
  have hM := (tendsto_finiteMartin_infiniteMartin enum D labels ha hb hG z).comp hs.tendsto_atTop
  have hTheta : Tendsto (fun n => (D (s n)).finiteMartin z) atTop (𝓝 (Theta z).im) := by
    apply (hconv.tendsto_at hz).im.congr'
    exact Eventually.of_forall (fun n => by
      dsimp only
      rw [(D (s n)).finiteMartin_eq_im hz.le,(D (s n)).finiteQuasimomentumExtension_eq hz]
      simp only [RCLike.im_eq_complex_im])
  exact tendsto_nhds_unique hM hTheta

#print axioms tendstoLocallyUniformly_finiteMartin_infiniteMartin
#print axioms infiniteMartin_eq_im_spectral_limit

end Cantor.InverseSpectral.Realization.Boundary
