module

public import Cantor.InverseSpectral.InfiniteAbel.NormalizedHilbertEquality
public import Cantor.InverseSpectral.InfiniteAbel.KernelBoundaryModulus.NormalizedL2

/-! # Actual L2 equality from the real Cauchy evaluation integrals

The actual L2 inner product is identified with the literal integrals
using canonical almost-everywhere representatives. Conjugate symmetry
aligns the inner-product order. Exact square mass one gives norm one,
so the proved normalized Hilbert algebra applies. The conclusion also
records actual almost-everywhere equality of the original functions.
No pairing identity or integrability is postulated beyond the stated
actual MemLp and the two real evaluation equalities.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Cantor.InverseSpectral.InfiniteAbel

open Complex Filter InnerProductSpace MeasureTheory Set
open scoped Topology ENNReal ComplexConjugate

theorem inner_toLp_normalized_difference {mu : Measure ℝ} {f g v : ℝ→ℂ}
    (hf : MemLp f 2 mu) (hg : MemLp g 2 mu) (hv : MemLp v 2 mu) (a b : ℝ) :
    inner ℂ (hv.toLp v) ((a : ℂ)⁻¹ • hf.toLp f-(b : ℂ)⁻¹ • hg.toLp g)=
      ∫x,(f x/(a : ℂ)-g x/(b : ℂ))*conj (v x)∂mu := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp,hv.coeFn_toLp,
    Lp.coeFn_smul ((a : ℂ)⁻¹) (hf.toLp f),Lp.coeFn_smul ((b : ℂ)⁻¹) (hg.toLp g),
    Lp.coeFn_sub ((a : ℂ)⁻¹ • hf.toLp f) ((b : ℂ)⁻¹ • hg.toLp g)]
      with x hfx hgx hvx hax hbx hsub
  simp only [Pi.sub_apply,Pi.smul_apply] at hsub hax hbx
  rw [hsub,hax,hbx,hfx,hgx,hvx]
  simp only [RCLike.inner_apply,smul_eq_mul,div_eq_mul_inv]
  ring

theorem normalized_L2_eq_of_real_evaluation
    {mu : Measure ℝ} {f g : ℝ→ℂ} (hf : MemLp f 2 mu) (hg : MemLp g 2 mu)
    (hmf : (∫x,‖f x‖^2∂mu)=1) (hmg : (∫x,‖g x‖^2∂mu)=1)
    {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hfirst : (∫x,(f x/(a : ℂ)-g x/(b : ℂ))*conj (f x)∂mu).re=0)
    (hsecond : (∫x,(f x/(a : ℂ)-g x/(b : ℂ))*conj (g x)∂mu).re=0) :
    a=b ∧ hf.toLp f=hg.toLp g ∧ f=ᵐ[mu]g := by
  let F : Lp ℂ 2 mu := hf.toLp f
  let G : Lp ℂ 2 mu := hg.toLp g
  let D : Lp ℂ 2 mu := (a : ℂ)⁻¹ • F-(b : ℂ)⁻¹ • G
  have hnormF : ‖F‖=1 := norm_toLp_eq_one_of_integral_norm_sq hf hmf
  have hnormG : ‖G‖=1 := norm_toLp_eq_one_of_integral_norm_sq hg hmg
  have hDF : (inner ℂ D F).re=(inner ℂ F D).re := by
    have hs := congrArg Complex.re (inner_conj_symm D F)
    simpa only [Complex.conj_re] using hs.symm
  have hDG : (inner ℂ D G).re=(inner ℂ G D).re := by
    have hs := congrArg Complex.re (inner_conj_symm D G)
    simpa only [Complex.conj_re] using hs.symm
  have hfirst' : (inner ℂ D F).re=0 := by
    rw [hDF,inner_toLp_normalized_difference hf hg hf a b]
    exact hfirst
  have hsecond' : (inner ℂ D G).re=0 := by
    rw [hDG,inner_toLp_normalized_difference hf hg hg a b]
    exact hsecond
  obtain ⟨hab,hFG⟩ := normalized_hilbert_eq_of_real_orthogonality hnormF hnormG ha hb hfirst' hsecond'
  refine ⟨hab,hFG,?_⟩
  have heq : ∀x : ℝ,F x=G x := fun x=>congrArg (fun v : Lp ℂ 2 mu=>v x) hFG
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hfx hgx
  exact hfx.symm.trans ((heq x).trans hgx)

#print axioms inner_toLp_normalized_difference
#print axioms normalized_L2_eq_of_real_evaluation

end Cantor.InverseSpectral.InfiniteAbel
