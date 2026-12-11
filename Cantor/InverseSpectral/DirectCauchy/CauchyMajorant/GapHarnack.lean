module

public import Cantor.InverseSpectral.DirectCauchy.ConeVerticalHarnack
public import TauCeti.Analysis.PDE.Harnack.Basic

/-! # Genuine uniform Harnack comparison over a carrier-free real gap

A fixed compact vertical segment lies in the preconnected open vertical
strip. Canonical Harnack and a real similarity give one constant for
every actual gap, scale, and nonnegative harmonic function on the full
carrier complement, including the real gap itself.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Cantor.InverseSpectral.DirectCauchy

open Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open Cantor.InverseSpectral.Realization.Boundary

theorem exists_uniform_gap_vertical_harnack :
    ∃C : ℝ,1≤C ∧ ∀(K : Set ℝ)(u : ℂ→ℝ),
      HarmonicOnNhd u (realCarrier K)ᶜ → (∀z∈(realCarrier K)ᶜ,0≤u z) →
      ∀(c d y : ℝ),0<d → (∀t∈K,d≤|t-c|) → 0≤y → y≤d →
        u ((c:ℂ)+(d:ℂ)*I)≤C*u ((c:ℂ)+(y:ℂ)*I) := by
  let U : Set ℂ := Complex.re ⁻¹' Ioo (-1:ℝ) 1
  let S : Set ℂ := (fun t : ℝ => (t:ℂ)*I) '' Icc (0:ℝ) 1
  have hUo : IsOpen U := isOpen_Ioo.preimage Complex.continuous_re
  have hUc : IsPreconnected U :=
    ((convex_Ioo (-1:ℝ) 1).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have hS : IsCompact S := isCompact_Icc.image (by fun_prop)
  have hSU : S⊆U := by
    rintro z ⟨t,ht,rfl⟩
    change -1<((t:ℂ)*I).re ∧ ((t:ℂ)*I).re<1
    norm_num
  obtain ⟨C,hC,hbound⟩ := hS.harnack_inequality hUo hUc hSU
  refine ⟨C+1,by linarith,?_⟩
  intro K u hu hu0 c d y hd hsep hy hyd
  let v : ℂ→ℝ := fun z => u ((c:ℂ)+d•z)
  have hmap (z : ℂ) (hz : z∈U) : (c:ℂ)+d•z∈(realCarrier K)ᶜ := by
    intro hcarr
    have hre : ((c:ℂ)+d•z).re=c+d*z.re := by simp
    have ht := hsep _ hcarr.2
    rw [hre,add_sub_cancel_left,abs_mul,abs_of_pos hd] at ht
    have hzre : |z.re|<1 := abs_lt.mpr hz
    have hlt : d*|z.re|<d := by nlinarith
    exact (not_lt_of_ge ht) hlt
  have hv : HarmonicOnNhd v U := fun z hz =>
    (harmonicAt_comp_const_add_smul_iff (c:ℂ) hd.ne').mpr (hu _ (hmap z hz))
  have hv0 : ∀z∈U,0≤v z := fun z hz => hu0 _ (hmap z hz)
  have hIS : I∈S := ⟨1,⟨by norm_num,le_rfl⟩,by simp⟩
  let q : ℂ := ((y/d:ℝ):ℂ)*I
  have hqS : q∈S := ⟨y/d,⟨div_nonneg hy hd.le,(div_le_one hd).mpr hyd⟩,rfl⟩
  have ht := hbound v hv hv0 I hIS q hqS
  have hqval : (c:ℂ)+d•q=(c:ℂ)+(y:ℂ)*I := by
    dsimp only [q]
    simp only [real_smul,smul_eq_mul,Complex.ofReal_div]
    field_simp [hd.ne']
    <;> ring
  change u ((c:ℂ)+d•I)≤C*u ((c:ℂ)+d•q) at ht
  rw [hqval] at ht
  have hnonneg : 0≤u ((c:ℂ)+(y:ℂ)*I) := by
    rw [←hqval]
    exact hu0 _ (hmap q (hSU hqS))
  simpa only [real_smul,smul_eq_mul] using
    ht.trans (mul_le_mul_of_nonneg_right (by linarith : C≤C+1) hnonneg)

#print axioms exists_uniform_gap_vertical_harnack

end Cantor.InverseSpectral.DirectCauchy
