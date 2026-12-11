module

public import Cantor.InverseSpectral.Comb.Symmetric.SlitSideNeighborhood
public import Cantor.InverseSpectral.Realization.Boundary.FiniteGapContinuation
public import Cantor.InverseSpectral.Comb.VaryingFinite.SlitCornerGeometry

/-! # Boundary convergence inside a common physical gap needs no density bound

The actual reflected finite spectral map has nonnegative imaginary part
on the full gap strip. Its reciprocal after adding i is therefore bounded
by one there. The genuine Schwarz estimate transfers interior convergence
to the real centre. Inverting recovers the actual spectral map value.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric Function TauCeti UpperHalfPlane
open Cantor.InverseSpectral.Realization Cantor.InverseSpectral.Realization.Boundary
open scoped Topology

theorem add_I_ne_zero_and_norm_inv_le_one {z : ℂ} (hz : 0≤z.im) :
    z+I≠0 ∧ ‖(z+I)⁻¹‖≤1 := by
  have hlo : 1≤‖z+I‖ := by
    have h := Complex.im_le_norm (z+I)
    simp only [Complex.add_im,Complex.I_im] at h
    linarith
  have hne : z+I≠0 := by
    intro he
    rw [he,norm_zero] at hlo
    linarith
  refine ⟨hne,?_⟩
  rw [norm_inv]
  exact (inv_le_one₀ (lt_of_lt_of_le zero_lt_one hlo)).mpr hlo

theorem finiteGapContinuation_real {N : ℕ} (D : FiniteGapData N) (j : Fin N) (x : ℝ) :
    D.finiteGapContinuation j (x:ℂ)=D.finiteQuasimomentumExtension (x:ℂ) := by
  rw [FiniteGapData.finiteGapContinuation,lineSchwarzReflection_of_coord_im_nonneg
    D.finiteQuasimomentumExtension (by simp) (by simp) (by simp)]

theorem tendsto_boundary_of_common_physical_gap {k : ℕ → ℕ}
    (D : ∀n,FiniteGapData (k n)) (j : ∀n,Fin (k n)) {A : ℂ → ℂ} {x R : ℝ}
    (hR : 0<R)
    (hball : ∀n,ball (x:ℂ) R⊆{z : ℂ|z.re∈Ioo ((D n).left (j n)) ((D n).right (j n))})
    (hconv : TendstoLocallyUniformlyOn (fun n => (D n).finiteQuasimomentumExtension) A atTop upperHalfPlaneSet)
    (hAc : ContinuousOn A {z : ℂ|0≤z.im}) (hAne : A (x:ℂ)+I≠0) :
    Tendsto (fun n => (D n).finiteQuasimomentumExtension (x:ℂ)) atTop (𝓝 (A (x:ℂ))) := by
  let f : ℕ → ℂ → ℂ := fun n z => ((D n).finiteGapContinuation (j n) ((x:ℂ)+z)+I)⁻¹
  let F : ℂ → ℂ := fun z => (A ((x:ℂ)+z)+I)⁻¹
  have htrans : MapsTo (fun z : ℂ => (x:ℂ)+z) (ball 0 R) (ball (x:ℂ) R) := by
    intro z hz
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz
  have hfd (n : ℕ) : DifferentiableOn ℂ (f n) (ball 0 R) := by
    have hd := ((D n).differentiableOn_finiteGapContinuation (j n)).mono (hball n)
    apply ((hd.comp (differentiableOn_id.const_add (x:ℂ)) htrans).add_const I).inv
    intro z hz
    exact (add_I_ne_zero_and_norm_inv_le_one (by
      change 0≤((D n).finiteGapContinuation (j n) ((x:ℂ)+z)).im
      rw [(D n).finiteGapContinuation_im]
      exact (D n).finiteMartin_nonneg _)).1
  have hb (n : ℕ) (z : ℂ) : ‖f n z‖≤1 :=
    (add_I_ne_zero_and_norm_inv_le_one (by
      rw [(D n).finiteGapContinuation_im]
      exact (D n).finiteMartin_nonneg _)).2
  have hmod (n : ℕ) (z : ℂ) (hz : ‖z‖<R) (_hzi : 0<z.im) :
      ‖f n z-f n 0‖≤(2/R)*‖z‖ := by
    have hmaps : MapsTo (f n) (ball 0 R) (closedBall (f n 0) 2) := by
      intro w hw
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hb n w,hb n 0])
    simpa only [dist_eq_norm,sub_zero] using
      Complex.dist_le_div_mul_dist_of_mapsTo_ball (hfd n) hmaps
        (show z∈ball (0:ℂ) R by simpa using hz)
  have hpoint (z : ℂ) (_hz : ‖z‖<R) (hzi : 0<z.im) :
      Tendsto (fun n => f n z) atTop (𝓝 (F z)) := by
    have hzx : (x:ℂ)+z∈upperHalfPlaneSet := by simpa using hzi
    have hlim := hconv.tendsto_at hzx
    have hAi : 0≤(A ((x:ℂ)+z)).im := le_of_tendsto_of_tendsto tendsto_const_nhds hlim.im
      (Eventually.of_forall (fun n => ((D n).finiteQuasimomentumExtension_bijOn.mapsTo hzx).2.1.le))
    have ht := (hlim.add_const I).inv₀ (add_I_ne_zero_and_norm_inv_le_one hAi).1
    apply ht.congr'
    filter_upwards with n
    simp only [f,F,(D n).finiteGapContinuation_upper _ hzx,
      (D n).finiteQuasimomentumExtension_eq hzx]
  have hFlim : Tendsto F (𝓝[{z : ℂ|‖z‖<R ∧ 0<z.im}] (0:ℂ)) (𝓝 (F 0)) := by
    have hmap : MapsTo (fun z : ℂ => (x:ℂ)+z) {z : ℂ|‖z‖<R ∧ 0<z.im}
        {z : ℂ|0≤z.im} := fun z hz => by simpa using hz.2.le
    have hAc0 : Tendsto A (𝓝[{z : ℂ|0≤z.im}] ((x:ℂ)+0)) (𝓝 (A (x:ℂ))) := by
      simpa only [add_zero] using (hAc (x:ℂ) (by simp)).tendsto
    have hTc : Continuous (fun z : ℂ => (x:ℂ)+z) := continuous_const.add continuous_id
    have hlim := tendsto_comp_from_within (z:=(0:ℂ)) hTc hmap hAc0
    simpa only [F,add_zero,Function.comp_apply] using (hlim.add_const I).inv₀ hAne
  have hcenter := tendsto_values_of_common_halfDisk_modulus hR hpoint hmod hFlim
  have hF0 : F 0≠0 := by simpa only [F,add_zero] using inv_ne_zero hAne
  have hfinal := (hcenter.inv₀ hF0).sub_const I
  simpa only [f,F,add_zero,finiteGapContinuation_real,inv_inv,add_sub_cancel_right] using hfinal

#print axioms add_I_ne_zero_and_norm_inv_le_one
#print axioms finiteGapContinuation_real
#print axioms tendsto_boundary_of_common_physical_gap

end Cantor.InverseSpectral.Comb
