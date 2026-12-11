module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Exact normalized-kernel Hilbert algebra from real orthogonality

Only the two real orthogonality identities produced by the actual
Cauchy jump integrals are needed. They force the normalized difference
to be zero. Norm one and positive real base values then determine the
normalizing constants and the original vectors exactly. No abstract
reproducing-kernel or Hardy-space property is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex InnerProductSpace

theorem normalized_hilbert_eq_of_real_orthogonality
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : H} (hf : ‖f‖=1) (hg : ‖g‖=1) {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hfirst : (inner ℂ ((a : ℂ)⁻¹ • f-(b : ℂ)⁻¹ • g) f).re=0)
    (hsecond : (inner ℂ ((a : ℂ)⁻¹ • f-(b : ℂ)⁻¹ • g) g).re=0) :
    a=b ∧ f=g := by
  let h : H := (a : ℂ)⁻¹ • f-(b : ℂ)⁻¹ • g
  change (inner ℂ h f).re=0 at hfirst
  change (inner ℂ h g).re=0 at hsecond
  have hinner : (inner ℂ h h).re=0 := by
    change (inner ℂ h ((a : ℂ)⁻¹ • f-(b : ℂ)⁻¹ • g)).re=0
    rw [inner_sub_right,inner_smul_right,inner_smul_right]
    change (((a : ℂ)⁻¹*inner ℂ h f)-((b : ℂ)⁻¹*inner ℂ h g)).re=0
    simp only [←ofReal_inv,sub_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
      hfirst,hsecond,mul_zero]
  have hh : h=0 := by
    have hn := norm_sq_eq_re_inner (𝕜 := ℂ) h
    change ‖h‖^2=(inner ℂ h h).re at hn
    rw [hinner] at hn
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  have hlinear : (a : ℂ)⁻¹ • f=(b : ℂ)⁻¹ • g := sub_eq_zero.mp hh
  have hnorm := congrArg norm hlinear
  simp only [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos ha,abs_of_pos hb,hf,hg,mul_one] at hnorm
  have hab : a=b := inv_injective hnorm
  refine ⟨hab,?_⟩
  rw [←hab] at hlinear
  have hscaled := congrArg (fun v : H=>(a : ℂ) • v) hlinear
  simpa only [smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne'),one_smul] using hscaled

#print axioms normalized_hilbert_eq_of_real_orthogonality

end Cantor.InverseSpectral.InfiniteAbel
