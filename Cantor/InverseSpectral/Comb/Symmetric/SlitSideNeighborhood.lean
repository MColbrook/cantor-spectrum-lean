module

public import Cantor.InverseSpectral.Comb.BoundaryLocalConnected
public import Cantor.InverseSpectral.Comb.Symmetric.HalfDiskInverseModulus
public import Cantor.InverseSpectral.Comb.VaryingFinite.CornerConvergence

/-! # Common neighborhoods at positive heights of an actual infinite slit

Local finiteness of the genuine summable-height slits isolates the one
vertical carrier through a positive-height point. Both adjacent open
half-discs therefore lie in the actual comb. This remains uniform over
all finite retained-slit domains, including when slit bases accumulate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.Comb.Data

open Set Complex Filter Metric
open scoped Topology

variable {J : Type*} [Countable J] (Q : Comb.Data J)

theorem exists_positive_height_slit_side_neighborhood (j : J) {t : ℝ}
    (ht : 0<t) (hth : t<Q.height j) :
    ∃R : ℝ,0<R ∧ R<Q.position j ∧ R<t ∧ R<Q.height j-t ∧
      MapsTo (fun z : ℂ => (Q.position j:ℂ)+(t:ℂ)*I+I*z)
        {z : ℂ|‖z‖<R ∧ 0<z.im} Q.domain ∧
      MapsTo (fun z : ℂ => (Q.position j:ℂ)+(t:ℂ)*I-I*z)
        {z : ℂ|‖z‖<R ∧ 0<z.im} Q.domain := by
  let w : ℂ := (Q.position j:ℂ)+(t:ℂ)*I
  have hwim : 0<w.im := by simpa [w] using ht
  have hwb : w∈Q.boundary := Or.inr ⟨hwim,j,by simp [w],by simpa [w] using hth.le⟩
  obtain ⟨O,hOo,hwO,hvertical⟩ := Q.exists_upper_boundary_vertical_neighborhood hwb hwim
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hOo w hwO
  let R : ℝ := min r (min (Q.position j) (min t (Q.height j-t)))/2
  have hR : 0<R := half_pos (lt_min hr (lt_min (Q.position_pos j) (lt_min ht (sub_pos.mpr hth))))
  have hRr : R<r := by
    have := min_le_left r (min (Q.position j) (min t (Q.height j-t)))
    dsimp only [R]
    linarith
  have hRu : R<Q.position j := by
    have h := (min_le_right r (min (Q.position j) (min t (Q.height j-t)))).trans (min_le_left _ _)
    dsimp only [R] at *
    linarith
  have hRt : R<t := by
    have h := (min_le_right r (min (Q.position j) (min t (Q.height j-t)))).trans
      ((min_le_right _ _).trans (min_le_left _ _))
    dsimp only [R] at *
    linarith
  have hRh : R<Q.height j-t := by
    have h := (min_le_right r (min (Q.position j) (min t (Q.height j-t)))).trans
      ((min_le_right _ _).trans (min_le_right _ _))
    dsimp only [R] at *
    linarith
  have hmaps {v : ℂ} (hvO : v∈O) (hvr : 0<v.re) (hvi : 0<v.im)
      (hne : v.re≠Q.position j) : v∈Q.domain := by
    refine ⟨hvr,hvi,fun k hk => ?_⟩
    by_contra hn
    have hvb : v∈Q.boundary := Or.inr ⟨hvi,k,hk,le_of_not_gt hn⟩
    have h := hvertical v ⟨hvb,hvO⟩
    have hwre : w.re=Q.position j := by simp [w]
    exact hne (h.trans hwre)
  refine ⟨R,hR,hRu,hRt,hRh,?_,?_⟩
  · intro z hz
    have hzn : ‖z‖<R := hz.1
    have hzi : 0<z.im := hz.2
    have hvO : w+I*z∈O := hball (by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_I,one_mul]
      exact hzn.trans hRr)
    have hre : 0<(w+I*z).re := by
      simp only [w,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
        Complex.ofReal_im,zero_mul,one_mul,mul_zero,sub_zero,add_zero]
      linarith [Complex.im_le_norm z]
    have him : 0<(w+I*z).im := by
      simp only [w,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
        Complex.ofReal_re,zero_mul,one_mul,mul_one,mul_zero,add_zero,zero_add]
      linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]
    have hne : (w+I*z).re≠Q.position j := by
      simp only [w,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
        Complex.ofReal_im,zero_mul,one_mul,mul_zero,sub_zero,add_zero]
      linarith
    exact hmaps hvO hre him hne
  · intro z hz
    have hzn : ‖z‖<R := hz.1
    have hzi : 0<z.im := hz.2
    have hvO : w-I*z∈O := hball (by
      rw [mem_ball,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_mul,norm_I,one_mul]
      exact hzn.trans hRr)
    have hre : 0<(w-I*z).re := by
      simp only [w,Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
        Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,one_mul,mul_zero,sub_zero,add_zero]
      linarith [Q.position_pos j]
    have him : 0<(w-I*z).im := by
      simp only [w,Complex.sub_im,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
        Complex.I_re,Complex.I_im,Complex.ofReal_re,zero_mul,one_mul,mul_one,mul_zero,add_zero,zero_add]
      linarith [Complex.re_le_norm z]
    have hne : (w-I*z).re≠Q.position j := by
      simp only [w,Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
        Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,one_mul,mul_zero,sub_zero,add_zero]
      linarith
    exact hmaps hvO hre him hne

#print axioms exists_positive_height_slit_side_neighborhood

end Cantor.InverseSpectral.Comb.Data

namespace Cantor.InverseSpectral.Comb

open Set Complex Filter Metric
open scoped Topology

theorem tendsto_values_of_common_halfDisk_modulus
    {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {v : ℕ → ℂ} {V : ℂ} {R C : ℝ}
    (hR : 0<R)
    (hpoint : ∀z : ℂ,‖z‖<R → 0<z.im → Tendsto (fun n => f n z) atTop (𝓝 (F z)))
    (hmod : ∀n z,‖z‖<R → 0<z.im → ‖f n z-v n‖≤C*‖z‖)
    (hFlim : Tendsto F (𝓝[{z : ℂ|‖z‖<R ∧ 0<z.im}] (0:ℂ)) (𝓝 V)) :
    Tendsto v atTop (𝓝 V) := by
  have homega : Tendsto (fun z : ℂ => C*‖z‖)
      (𝓝[{z : ℂ|‖z‖<R ∧ 0<z.im}] (0:ℂ)) (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using
      ((continuous_norm.tendsto (0:ℂ)).const_mul C).mono_left nhdsWithin_le_nhds
  obtain ⟨W,hW,hb,hlim⟩ := exists_tendsto_corner_of_common_modulus
    (mem_closure_openHalfDisk (by simpa using hR) le_rfl)
    (fun z hz => hpoint z hz.1 hz.2) homega (fun n z hz => hmod n z hz.1 hz.2)
  haveI : (𝓝[{z : ℂ|‖z‖<R ∧ 0<z.im}] (0:ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_openHalfDisk (by simpa using hR) le_rfl)
  have heq : W=V := tendsto_nhds_unique hlim hFlim
  simpa only [heq] using hW

#print axioms tendsto_values_of_common_halfDisk_modulus

end Cantor.InverseSpectral.Comb
