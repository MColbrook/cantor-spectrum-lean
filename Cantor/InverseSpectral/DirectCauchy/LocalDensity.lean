module

public import Cantor.InverseSpectral.DirectCauchy.Compactification

/-! # Quantitative homogeneous density in the actual compactified local charts

A physical interval of radius r(x+1)²/4 maps inside the compactified
interval of radius r, when r ≤ 1/(x+1). Its inverse Jacobian loses at
most a factor four. Thus original density κ gives actual compactified
density κ/16 on every such interval. All volume transport uses the proved
Jacobian identity; no geometric preservation hypothesis is introduced.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Set
open scoped Topology ENNReal

theorem compactification_local_window {x r : ℝ} (hx : 0≤x) (hr : 0<r)
    (hsmall : r≤spectralCompactification x) {y : ℝ}
    (hy : y∈Ioo (x-r*(x+1)^2/4) (x+r*(x+1)^2/4)) :
    spectralCompactification y∈Ioo (spectralCompactification x-r) (spectralCompactification x+r) := by
  let a : ℝ := x+1
  let d : ℝ := r*a^2/4
  have ha : 0<a := by dsimp only [a];linarith
  have hm := mul_le_mul_of_nonneg_right hsmall ha.le
  change r*a≤a⁻¹*a at hm
  rw [inv_mul_cancel₀ ha.ne'] at hm
  have hd : d≤a/4 := by dsimp only [d];nlinarith
  have hxy : |x-y|<d := by
    rw [abs_lt]
    change x-r*a^2/4<y ∧ y<x+r*a^2/4 at hy
    dsimp only [d]
    constructor <;> linarith [hy.1,hy.2]
  have hya : a/2≤y+1 := by
    have hyl : x-d<y := hy.1
    dsimp only [a] at *
    linarith
  have hypos : 0<y+1 := lt_of_lt_of_le (half_pos ha) hya
  have hden : 0<(y+1)*a := mul_pos hypos ha
  have hdenlow : a^2/2≤(y+1)*a := by nlinarith
  have heq : spectralCompactification y-spectralCompactification x=(x-y)/((y+1)*a) := by
    dsimp only [spectralCompactification,a]
    field_simp
    ring
  have hnear : |spectralCompactification y-spectralCompactification x|<r := by
    rw [heq,abs_div,abs_of_pos hden]
    apply (div_lt_iff₀ hden).mpr
    have hscale := mul_le_mul_of_nonneg_left hdenlow hr.le
    dsimp only [d] at hxy
    nlinarith [sq_pos_of_pos ha]
  exact ⟨by linarith [(abs_lt.mp hnear).1],by linarith [(abs_lt.mp hnear).2]⟩

theorem compactification_local_density {E : Set ℝ} (hE : IsClosed E)
    (hmin : IsLeast E 0) {kappa : ℝ} (hk : 0<kappa)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    {x r : ℝ} (hx : x∈E) (hr : 0<r) (hsmall : r≤spectralCompactification x) :
    ENNReal.ofReal (kappa*r/16)≤volume (compactSpectrum E∩
      Ioo (spectralCompactification x-r) (spectralCompactification x+r)) := by
  let a : ℝ := x+1
  let d : ℝ := r*a^2/4
  let R : ℝ := x+d
  let S : Set ℝ := E∩Ioo (x-d) (x+d)
  have hx0 : 0≤x := hmin.2 hx
  have ha : 0<a := by dsimp only [a];linarith
  have hd : 0<d := by dsimp only [d];positivity
  have hR : 0≤R := by dsimp only [R];linarith
  have hS : MeasurableSet S := hE.measurableSet.inter measurableSet_Ioo
  have hSR : S⊆Icc 0 R := fun y hy => ⟨hmin.2 hy.1,hy.2.2.le⟩
  have hmass : ENNReal.ofReal (kappa*d)≤volume S := hden x hx d hd
  have hm := mul_le_mul_of_nonneg_right hsmall ha.le
  change r*a≤a⁻¹*a at hm
  rw [inv_mul_cancel₀ ha.ne'] at hm
  have hda : d≤a/4 := by dsimp only [d];nlinarith
  have hRpos : 0<R+1 := by linarith
  have hRupper : R+1≤2*a := by dsimp only [R,a] at *;linarith
  have hRsq : (R+1)^2≤4*a^2 := by nlinarith
  have hcoef : kappa*r/16≤((R+1)^2)⁻¹*(kappa*d) := by
    rw [←div_eq_inv_mul]
    apply (le_div_iff₀ (sq_pos_of_pos hRpos)).mpr
    have hs := mul_le_mul_of_nonneg_left hRsq (mul_nonneg hk.le hr.le)
    dsimp only [d]
    nlinarith
  have hsub : spectralCompactification '' S⊆compactSpectrum E∩
      Ioo (spectralCompactification x-r) (spectralCompactification x+r) := by
    rintro z ⟨y,hy,rfl⟩
    refine ⟨Or.inr ⟨y,hy.1,rfl⟩,?_⟩
    exact compactification_local_window hx0 hr hsmall hy.2
  calc
    ENNReal.ofReal (kappa*r/16)≤ENNReal.ofReal (((R+1)^2)⁻¹*(kappa*d)) :=
      ENNReal.ofReal_le_ofReal hcoef
    _ = ENNReal.ofReal (((R+1)^2)⁻¹)*ENNReal.ofReal (kappa*d) :=
      ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))
    _ ≤ ENNReal.ofReal (((R+1)^2)⁻¹)*volume S := by gcongr
    _ ≤ volume (spectralCompactification '' S) := volume_compactification_image_ge hS hR hSR
    _ ≤ _ := measure_mono hsub

#print axioms compactification_local_window
#print axioms compactification_local_density

end Cantor.InverseSpectral.DirectCauchy
