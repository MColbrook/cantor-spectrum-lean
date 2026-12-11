module

public import Cantor.InverseSpectral.Comb.Symmetric.SpectralLimit
public import TauCeti.Analysis.Complex.Conformal.Vitali

/-! # Actual spectral convergence determines the full Pick-lift convergence

The physical budget bounds the genuine finite lifts locally. Actual
spectral convergence gives their values on the first quadrant. Canonical
Vitali constructs the whole-half-plane limit, and the proved reflection
and actual negative upper limits identify it with the closed Pick lift
of the same original spectral map.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization Cantor.InverseSpectral.Realization.Boundary
open scoped Topology BigOperators

theorem tendstoLocallyUniformly_finitePickLift_of_spectral_convergence {k : ℕ → ℕ}
    (D : ∀n,FiniteGapData (k n)) {A : ℂ → ℂ} {G : ℝ}
    (hG : ∀n,(∑j : Fin (k n),((D n).right j-(D n).left j))≤G)
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentumExtension) A atTop upperHalfPlaneSet)
    (hAc : ContinuousOn A {z : ℂ|0≤z.im}) :
    TendstoLocallyUniformlyOn (fun n => (D n).finitePickLift)
      (closedPickExtension A) atTop upperHalfPlaneSet := by
  let Q : Set ℂ := {w | 0<w.re ∧ 0<w.im}
  have hQo : IsOpen Q := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hz0 : (1+I:ℂ)∈Q := by simp [Q]
  have hacc : AccPt (1+I:ℂ) (𝓟 Q) := by
    change (𝓝[≠] (1+I:ℂ)⊓𝓟 Q).NeBot
    have hQnhds : Q∈𝓝[≠] (1+I:ℂ) := nhdsWithin_le_nhds (hQo.mem_nhds hz0)
    rw [inf_eq_left.mpr (le_principal_iff.mpr hQnhds)]
    infer_instance
  have hpoint (w : ℂ) (hw : w∈Q) :
      Tendsto (fun n => (D n).finitePickLift w) atTop (𝓝 (closedPickExtension A w)) := by
    have hsq : w^2∈upperHalfPlaneSet := by
      change 0<(w^2).im
      simpa only [pow_two,Complex.mul_im] using add_pos (mul_pos hw.1 hw.2) (mul_pos hw.2 hw.1)
    have h := hconv.tendsto_at hsq
    rw [closedPickExtension_of_re_nonneg A hw.1.le]
    exact h.congr' (Eventually.of_forall (fun n => ((D n).finitePickLift_of_re_nonneg hw.1.le).symm))
  obtain ⟨F,hFd,hmatch,hFconv⟩ := vitali_of_tendsto isOpen_upperHalfPlaneSet
    (convex_halfSpace_im_gt 0).isPreconnected (fun n => (D n).differentiableOn_finitePickLift)
    (isLocallyBoundedOn_finitePickLift D hG) (fun (w : ℂ) (hw : w∈Q) => hw.2)
    (show (1+I:ℂ)∈upperHalfPlaneSet by simp) hacc hpoint
  have hpull : EqOn A (F ∘ spectralPrincipalRoot) upperHalfPlaneSet := by
    intro z hz
    have hr := spectralPrincipalRoot_re_im_pos hz
    have h := hmatch ⟨hr.1,hr.2⟩
    rw [closedPickExtension_of_re_nonneg A hr.1.le,
      spectralPrincipalRoot_sq (by
        intro he;have hp : 0<z.im := hz;rw [he,Complex.zero_im] at hp;exact lt_irrefl _ hp)] at h
    exact h.symm
  have haxis (y : ℝ) (hy : 0<y) : F ((y:ℂ)*I)=A (((-(y^2):ℝ)):ℂ) := by
    let z : ℂ := (((-(y^2):ℝ)):ℂ)
    have hA : Tendsto A (𝓝[upperHalfPlaneSet] z) (𝓝 (A z)) :=
      ((hAc z (by change 0≤(((-(y^2):ℝ)):ℂ).im;rw [Complex.ofReal_im])).mono
        (fun (w : ℂ) (hw : w∈upperHalfPlaneSet) => by
          change 0≤w.im
          exact (show 0<w.im from hw).le)).tendsto
    have hF := spectralPullback_negative_upper_limit hFd hy
    have hlim : Tendsto A (𝓝[upperHalfPlaneSet] z) (𝓝 (F ((y:ℂ)*I))) := by
      apply hF.congr'
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (hpull hw).symm
    exact (tendsto_nhds_unique hA hlim).symm
  have heq : EqOn F (closedPickExtension A) upperHalfPlaneSet :=
    fun w hw => (closedPickExtension_eq_pick_limit hFd hpull haxis
      (fun z hz => pick_limit_reflection D hFconv hz) hw).symm
  exact hFconv.congr_right heq

#print axioms tendstoLocallyUniformly_finitePickLift_of_spectral_convergence

end Cantor.InverseSpectral.Comb
