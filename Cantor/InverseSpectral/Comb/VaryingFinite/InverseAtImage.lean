module

public import Cantor.InverseSpectral.Comb.VaryingFinite.LimitImage
public import Cantor.InverseSpectral.Comb.MovingEvaluation

/-! # Actual inverse convergence at every point of the limiting image

Hurwitz constructs source preimages near the limiting source point.
Actual injectivity identifies these with the genuine inverses. This
argument requires no assertion about surjectivity of the limiting map.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open scoped Topology

theorem tendsto_inverse_at_limit_image {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hfd : ∀ n, DifferentiableOn ℂ (f n) upperHalfPlaneSet)
    (hinj : ∀ n, InjOn (f n) upperHalfPlaneSet)
    (hf : TendstoLocallyUniformlyOn f F atTop upperHalfPlaneSet)
    (hnc : ∀ v, ¬ ∀ z ∈ upperHalfPlaneSet, F z = v)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    Tendsto (fun n => invFunOn (f n) upperHalfPlaneSet (F z)) atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  have he := hurwitz_eventually_exists_eq isOpen_upperHalfPlaneSet
    (convex_halfSpace_im_gt 0).isPreconnected (Eventually.of_forall hfd)
    hf hz rfl (hnc (F z)) hepsilon
  filter_upwards [he] with n hn
  obtain ⟨w,hw,heq⟩ := hn
  have hi : invFunOn (f n) upperHalfPlaneSet (F z) = w := by
    rw [← heq]
    exact (hinj n).leftInvOn_invFunOn hw.1
  rw [hi]
  exact hw.2

#print axioms tendsto_inverse_at_limit_image

end Cantor.InverseSpectral.Comb
