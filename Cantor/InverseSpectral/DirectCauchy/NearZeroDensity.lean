module

public import Cantor.InverseSpectral.DirectCauchy.LocalDensity
public import Cantor.InverseSpectral.Realization.Boundary.HomogeneousDecay

/-! # Actual compactified density at the original point at infinity

Original density at zero forces physical mass between 2/r and 4/(κr).
The exact inverse Jacobian carries this to positive mass between zero
and r/2 in the compactified set. This proves regular density at the
added point zero; its homogeneity is not silently assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Filter MeasureTheory Set
open scoped Topology ENNReal

theorem compactification_near_zero_density {E : Set ℝ} (hE : IsClosed E)
    (hmin : IsLeast E 0) {kappa : ℝ} (hk : 0<kappa) (hk1 : kappa≤1)
    (hden : ∀x∈E,∀r : ℝ,0<r →
      ENNReal.ofReal (kappa*r)≤volume (E∩Ioo (x-r) (x+r)))
    {r : ℝ} (hr : 0<r) (hr1 : r≤1) :
    ENNReal.ofReal (kappa^2*r/100)≤
      volume (compactSpectrum E∩Ioo 0 (r/2)) := by
  let R : ℝ := 4/(kappa*r)
  let a : ℝ := 2/r
  let S : Set ℝ := E∩Icc a R
  have hkr : 0<kappa*r := mul_pos hk hr
  have hR : 0<R := by dsimp only [R];positivity
  have ha : 0<a := by dsimp only [a];positivity
  have hS : MeasurableSet S := hE.measurableSet.inter measurableSet_Icc
  have hSR : S⊆Icc 0 R := fun x hx => ⟨ha.le.trans hx.2.1,hx.2.2⟩
  have hSfin : volume S≠∞ := measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne
  have hmass0 : kappa*R≤volume.real (E∩Icc 0 R) := by
    have hm := Realization.Boundary.homogeneous_interval_mass hE hR hk (hden 0 hmin.1 R hR)
    have heq : E∩Icc (0-R) (0+R)=E∩Icc 0 R := by
      ext x
      constructor
      · rintro ⟨hx,hxl,hxr⟩
        exact ⟨hx,hmin.2 hx,by simpa using hxr⟩
      · rintro ⟨hx,hxl,hxr⟩
        exact ⟨hx,by linarith,hxr.trans_eq (by ring)⟩
    simpa only [heq] using hm
  have hsub : E∩Icc 0 R⊆Icc 0 a∪S := by
    rintro x ⟨hx,hx0,hxR⟩
    by_cases hxa : x≤a
    · exact Or.inl ⟨hx0,hxa⟩
    · exact Or.inr ⟨hx,(le_of_not_ge hxa),hxR⟩
  have hUnionfin : volume (Icc 0 a∪S)≠∞ := by
    apply ne_of_lt
    exact (measure_union_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨measure_Icc_lt_top,hSfin.lt_top⟩)
  have hmeasure : volume.real (E∩Icc 0 R)≤a+volume.real S := by
    have hu := (measureReal_mono hsub hUnionfin).trans (measureReal_union_le (Icc 0 a) S)
    have hia : volume.real (Icc (0:ℝ) a)=a := by
      simp [Measure.real,Real.volume_Icc,ha.le]
    rw [hia] at hu
    exact hu
  have hphysical : 2/r≤volume.real S := by
    have heq : kappa*R=4/r := by dsimp only [R];field_simp
    rw [heq] at hmass0
    dsimp only [a] at hmeasure
    have hsplit : 4/r=2/r+2/r := by ring
    rw [hsplit] at hmass0
    linarith
  have hphysicalENN : ENNReal.ofReal (2/r)≤volume S := by
    rw [←ENNReal.ofReal_toReal hSfin]
    exact ENNReal.ofReal_le_ofReal hphysical
  have hRpos : 0<R+1 := by linarith
  have hkr1 : kappa*r≤1 := (mul_le_mul_of_nonneg_right hk1 hr.le).trans (by simpa using hr1)
  have hscale : (R+1)*(kappa*r)≤5 := by
    have heq : R*(kappa*r)=4 := by dsimp only [R];field_simp
    nlinarith
  have hscaleSq : (R+1)^2*(kappa*r)^2≤25 := by
    nlinarith [sq_nonneg ((R+1)*(kappa*r)),mul_pos hRpos hkr]
  have hcoef : kappa^2*r/100≤((R+1)^2)⁻¹*(2/r) := by
    rw [←div_eq_inv_mul]
    apply (le_div_iff₀ (sq_pos_of_pos hRpos)).mpr
    apply (le_div_iff₀ hr).mpr
    nlinarith [hscaleSq]
  have hImage : spectralCompactification '' S⊆compactSpectrum E∩Ioo 0 (r/2) := by
    rintro z ⟨x,hx,rfl⟩
    have hx0 : 0≤x := hmin.2 hx.1
    refine ⟨Or.inr ⟨x,hx.1,rfl⟩,spectralCompactification_pos hx0,?_⟩
    have hxA : 2/r≤x := hx.2.1
    have hdenom : 0<x+1 := by linarith
    change (x+1)⁻¹<r/2
    rw [←one_div]
    apply (div_lt_iff₀ hdenom).mpr
    have hxmul := (div_le_iff₀ hr).mp hxA
    nlinarith
  calc
    ENNReal.ofReal (kappa^2*r/100)≤ENNReal.ofReal (((R+1)^2)⁻¹*(2/r)) :=
      ENNReal.ofReal_le_ofReal hcoef
    _ = ENNReal.ofReal (((R+1)^2)⁻¹)*ENNReal.ofReal (2/r) :=
      ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))
    _ ≤ ENNReal.ofReal (((R+1)^2)⁻¹)*volume S := by gcongr
    _ ≤ volume (spectralCompactification '' S) := volume_compactification_image_ge hS hR.le hSR
    _ ≤ _ := measure_mono hImage

#print axioms compactification_near_zero_density

end Cantor.InverseSpectral.DirectCauchy
