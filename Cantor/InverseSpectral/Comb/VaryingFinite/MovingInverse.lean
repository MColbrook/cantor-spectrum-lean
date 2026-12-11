module

public import Cantor.InverseSpectral.Comb.VaryingFinite.InverseAtImage

/-! # Genuine inverse convergence at moving target points

Subtracting the convergent targets gives actual locally uniform
convergence. Hurwitz constructs nearby preimages of each moving target;
actual injectivity identifies them with the genuine inverse values.
-/

@[expose] public noncomputable section

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open scoped Topology

theorem tendsto_moving_inverse_at_limit_image
    {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {w : ℕ → ℂ} {v z : ℂ}
    (hfd : ∀ n, DifferentiableOn ℂ (f n) upperHalfPlaneSet)
    (hinj : ∀ n, InjOn (f n) upperHalfPlaneSet)
    (hf : TendstoLocallyUniformlyOn f F atTop upperHalfPlaneSet)
    (hnc : ∀ c, ¬ ∀ x ∈ upperHalfPlaneSet, F x = c)
    (hw : Tendsto w atTop (𝓝 v)) (hz : z ∈ upperHalfPlaneSet) (hFz : F z = v) :
    Tendsto (fun n => invFunOn (f n) upperHalfPlaneSet (w n)) atTop (𝓝 z) := by
  have hconv := locallyUniform_sub_moving_constant isOpen_upperHalfPlaneSet hf hw
  have hnonzero : ¬ ∀ x ∈ upperHalfPlaneSet, F x-v = 0 := by
    intro h
    exact hnc v (fun x hx => sub_eq_zero.mp (h x hx))
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  have he := hurwitz_eventually_exists_eq isOpen_upperHalfPlaneSet
    (convex_halfSpace_im_gt 0).isPreconnected
    (Eventually.of_forall (fun n => (hfd n).sub_const (w n))) hconv hz
    (sub_eq_zero.mpr hFz) hnonzero hepsilon
  filter_upwards [he] with n hn
  obtain ⟨x,hx,hvalue⟩ := hn
  have hfx : f n x = w n := sub_eq_zero.mp hvalue
  have hi : invFunOn (f n) upperHalfPlaneSet (w n) = x := by
    rw [← hfx]
    exact (hinj n).leftInvOn_invFunOn hx.1
  rw [hi]
  exact hx.2

#print axioms tendsto_moving_inverse_at_limit_image

end Cantor.InverseSpectral.Comb
