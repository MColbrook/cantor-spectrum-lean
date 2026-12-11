module

public import Cantor.InverseSpectral.DirectCauchy.HarmonicLift

/-! # Genuine uniform cone-to-vertical Harnack comparison

Canonical Harnack on the fixed compact segment [-1,1]+i in the upper
half-plane is transported by an actual real affine similarity. This
compares every point in the aperture-one cone with the vertical point
at the same height, uniformly over all positive heights and centres.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex InnerProductSpace Metric Set TauCeti UpperHalfPlane
open Cantor.InverseSpectral.HomogeneousPW

theorem exists_uniform_cone_vertical_harnack :
    ∃C : ℝ,1≤C ∧ ∀u : ℂ→ℝ,HarmonicOnNhd u upperHalfPlaneSet →
      (∀z∈upperHalfPlaneSet,0≤u z) → ∀c : ℝ,∀z : ℂ,
      0<z.im → |z.re-c|<z.im → u z≤C*u ((c:ℂ)+(z.im:ℂ)*I) := by
  let S : Set ℂ := (fun t : ℝ => (t:ℂ)+I) '' Icc (-1:ℝ) 1
  have hS : IsCompact S := isCompact_Icc.image (by fun_prop)
  have hUo : IsOpen upperHalfPlaneSet := by
    change IsOpen {z : Complex | (0 : Real)<z.im}
    exact isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected upperHalfPlaneSet :=
    ((convex_Ioi (0:ℝ)).linear_preimage Complex.imCLM.toLinearMap).isPreconnected
  have hSU : S⊆upperHalfPlaneSet := by
    rintro z ⟨t,ht,rfl⟩
    change 0<((t:ℂ)+I).im
    norm_num
  obtain ⟨C,hC,hcomp⟩ := hS.harnack_inequality hUo hUc hSU
  refine ⟨C+1,by linarith,?_⟩
  intro u hu hu0 c z hz hcone
  let v : ℂ→ℝ := fun w => u ((c:ℂ)+z.im • w)
  have hmap (w : ℂ) (hw : w∈upperHalfPlaneSet) : (c:ℂ)+z.im • w∈upperHalfPlaneSet := by
    change 0<((c:ℂ)+z.im • w).im
    simpa only [real_smul,smul_eq_mul,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
      Complex.ofReal_re,zero_mul,add_zero,zero_add] using! mul_pos hz hw
  have hv : HarmonicOnNhd v upperHalfPlaneSet := fun w hw =>
    (harmonicAt_comp_const_add_smul_iff (c:ℂ) hz.ne').mpr (hu _ (hmap w hw))
  have hv0 : ∀w∈upperHalfPlaneSet,0≤v w := fun w hw => hu0 _ (hmap w hw)
  let w : ℂ := (((z.re-c)/z.im:ℝ):ℂ)+I
  have hwS : w∈S := by
    refine ⟨(z.re-c)/z.im,?_,rfl⟩
    have ht := abs_lt.mp hcone
    exact ⟨(le_div_iff₀ hz).2 (by linarith [ht.1]),(div_le_iff₀ hz).2 (by linarith [ht.2])⟩
  have hIS : I∈S := ⟨0,⟨by norm_num,by norm_num⟩,by simp⟩
  have ht := hcomp v hv hv0 w hwS I hIS
  have hval : (c:ℂ)+z.im • w=z := by
    apply Complex.ext
    · dsimp only [w]
      simp only [real_smul,smul_eq_mul,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
        Complex.ofReal_im,zero_mul,sub_zero,Complex.I_re,add_zero]
      field_simp
      <;> ring
    · simp [w,real_smul,smul_eq_mul]
  change u ((c:ℂ)+z.im • w)≤C*u ((c:ℂ)+z.im • I) at ht
  rw [hval] at ht
  have hnonneg : 0≤u ((c:ℂ)+z.im • I) := hu0 _ (hmap I (by change 0<I.im;norm_num))
  have hbound := ht.trans (mul_le_mul_of_nonneg_right (by linarith : C≤C+1) hnonneg)
  simpa only [real_smul,smul_eq_mul] using! hbound

#print axioms exists_uniform_cone_vertical_harnack

end Cantor.InverseSpectral.DirectCauchy
